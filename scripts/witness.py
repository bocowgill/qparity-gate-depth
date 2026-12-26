"""Generate the helper-free balanced QParity refutation as a Lean fixture.

The compiler emits ordinary resolution and universal reduction only. The
generated fixture is an independent input to the Lean checker.
"""
import argparse
import itertools
from dataclasses import dataclass
from pathlib import Path


@dataclass(frozen=True, order=True)
class Literal:
    var: int
    positive: bool

    def negate(self):
        return Literal(self.var, not self.positive)


def clause(*literals):
    result = tuple(sorted(set(literals)))
    assert len(result) == len({literal.var for literal in result}), result
    return result


def xor_rows(left, right, out):
    names = sorted({v for v in (left, right) if v is not None})
    for bits in itertools.product((False, True), repeat=len(names)):
        env = dict(zip(names, bits))
        a, b = env.get(left, False), env.get(right, False)
        yield clause(*(Literal(v, not env[v]) for v in names), Literal(out, a ^ b))


@dataclass(frozen=True)
class Node:
    start: int
    end: int
    root: int
    depth: int
    children: tuple


class Refutation:
    def __init__(self, matrix, z):
        self.matrix = matrix
        self.z = z
        self.steps = [("axiom", (i,), c) for i, c in enumerate(matrix)]
        self.lines = {c: i for i, c in enumerate(matrix)}

    def put(self, rule, args, c):
        i = len(self.steps)
        self.steps.append((rule, args, c))
        self.lines[c] = i
        return c

    def resolve(self, p, q, v):
        assert v != self.z
        pos = Literal(v, True)
        neg = pos.negate()
        if neg in p and pos in q:
            p, q = q, p
        assert pos in p and neg in q, (p, q, v)
        result = clause(*(l for l in (*p, *q) if l.var != v))
        return self.put("resolve", (self.lines[p], self.lines[q], v), result)

    def reduce(self, p):
        assert any(l.var == self.z for l in p)
        assert all(l.var <= self.z for l in p)
        result = clause(*(l for l in p if l.var != self.z))
        return self.put("reduce", (self.lines[p], self.z), result)


def build(n, k, h):
    assert n >= 2 and k >= 0 and h >= 0
    capacity = 2**h
    m = max(1, n - k, (n + capacity - 1) // capacity)
    z = n + (n - m)

    def endpoint(r):
        if r == 0:
            return None
        return 0 if r == 1 else z + r - 1

    early_gates = []

    def tree(start, size, height):
        if size == 1:
            return Node(start, start + 1, start, 0, ())
        left_size = min(2**(height - 1), size - 1)
        left = tree(start, left_size, height - 1)
        right = tree(start + left_size, size - left_size, height - 1)
        out = n + len(early_gates)
        early_gates.append((left.root, right.root, out))
        return Node(start, start + size, out, 1 + max(left.depth, right.depth), (left, right))

    roots = []
    start = 0
    for blocks_remaining in range(m, 0, -1):
        size = min(capacity, n - start - (blocks_remaining - 1))
        roots.append(tree(start, size, h))
        start += size
    assert start == n and len(early_gates) == n - m
    assert max(t.depth for t in roots) <= h
    assert len(early_gates) <= k
    matrix = [row for gate in early_gates for row in xor_rows(*gate)]
    for r in range(2, n + 1):
        matrix.extend(xor_rows(endpoint(r - 1), r - 1, endpoint(r)))
    matrix.extend(clause(Literal(z, b), Literal(endpoint(n), b)) for b in (True, False))
    ref = Refutation(matrix, z)

    def bridge(t):
        if not t.children:
            return
        left, right = t.children
        bridge(left)
        bridge(right)
        a, c, b = endpoint(t.start), endpoint(left.end), endpoint(t.end)
        for a_bit in ((False,) if a is None else (False, True)):
            a_guard = () if a is None else (Literal(a, not a_bit),)
            for out_bit in (False, True):
                guarded = []
                for l_bit in (False, True):
                    r_bit = l_bit ^ out_bit
                    mid_bit = a_bit ^ l_bit
                    right_clause = clause(Literal(c, not mid_bit),
                                          Literal(right.root, not r_bit),
                                          Literal(b, a_bit ^ out_bit))
                    if a is None and left.end == 1:
                        # t_1 and the left child are literally the same input.
                        joined = right_clause
                    else:
                        left_clause = clause(*a_guard, Literal(left.root, not l_bit),
                                             Literal(c, mid_bit))
                        joined = ref.resolve(left_clause, right_clause, c)
                    gate_clause = clause(Literal(left.root, not l_bit),
                                         Literal(right.root, r_bit),
                                         Literal(t.root, not out_bit))
                    guarded.append(ref.resolve(joined, gate_clause, right.root))
                result = ref.resolve(*guarded, left.root)
                assert result == clause(*a_guard, Literal(t.root, not out_bit),
                                        Literal(b, a_bit ^ out_bit))

    for t in roots:
        bridge(t)

    def recurse(guard, prefix, j):
        late = endpoint(roots[j - 1].end)
        have = clause(*guard, Literal(late, prefix))
        assert have in ref.lines
        if j == m:
            conflict = clause(Literal(z, not prefix), Literal(late, not prefix))
            return ref.reduce(ref.resolve(have, conflict, late))
        t = roots[j]
        children = []
        for bit in (False, True):
            edge = clause(Literal(late, not prefix), Literal(t.root, not bit),
                          Literal(endpoint(t.end), prefix ^ bit))
            ref.resolve(have, edge, late)
            children.append(recurse((*guard, Literal(t.root, not bit)), prefix ^ bit, j + 1))
        return ref.resolve(*children, t.root)

    initial_depth = 1 if m < n else 2
    guards = {}
    for bits in itertools.product((False, True), repeat=initial_depth):
        prefix = sum(bits) % 2 == 1
        guard = tuple(Literal(roots[i].root, not bit) for i, bit in enumerate(bits))
        guards[bits] = recurse(guard, prefix, initial_depth)
    for width in reversed(range(initial_depth)):
        for bits in itertools.product((False, True), repeat=width):
            guards[bits] = ref.resolve(guards[bits + (False,)], guards[bits + (True,)],
                                       roots[width].root)
    assert ref.steps[-1][-1] == ()
    assert sum(kind == "reduce" for kind, _, _ in ref.steps) == 2**m
    assert len(ref.steps) <= len(matrix) + 20 * (n - m) + 5 * 2**m
    assert len(matrix) == 4 * (n - m) + 4 * n - 2
    blocks = [("ex", list(range(z))), ("all", [z]), ("ex", list(range(z + 1, z + n)))]
    return blocks, ref, m


def lean_list(values):
    return "[" + ", ".join(values) + "]"


def lean_clause(c):
    return lean_list(f"⟨{l.var}, {str(l.positive).lower()}⟩" for l in c)


def emit(cases):
    out = ["import QParity.TwoInputs", "", "open ChessPerfectPlay.QResolution", ""]
    for case, (n, k, h) in enumerate(cases):
        blocks, ref, m = build(n, k, h)
        prefix = lean_list(f"⟨.{q}, {vs}⟩" for q, vs in blocks)
        matrix = lean_list(lean_clause(c) for c in ref.matrix)
        out.append(f"def f{case} : Formula := ⟨{prefix}, {matrix}⟩")
        names = []
        for start in range(0, len(ref.steps), 64):
            name = f"s{case}_{start}"
            names.append(name)
            out.append(f"def {name} : List Step := [")
            chunk = ref.steps[start:start + 64]
            out.extend(
                f"  .{kind} {' '.join(map(str, args))} {lean_clause(c)}{',' if i+1 < len(chunk) else ']'}"
                for i, (kind, args, c) in enumerate(chunk)
            )
        out.extend([f"def s{case} : List Step := {' ++ '.join(names)}",
                    f"#guard verify f{case} s{case}", f"#guard reductionCount s{case} == {2**m}", ""])
    return "\n".join(out)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path)
    args = parser.parse_args()
    cases = [(2,0,0), (2,1,1), (3,2,2), (4,2,1), (5,3,2), (6,2,3),
             (7,6,1), (8,7,3), (10,7,2), (10,2,5)]
    args.output.write_text(emit(cases))


if __name__ == "__main__":
    main()
