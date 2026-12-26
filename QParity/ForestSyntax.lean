module

public import QParity.Blocking
public import QParity.Charging
public import QParity.BridgeUpper

@[expose] public section

namespace QParity

open ChessPerfectPlay.QResolution ChessPerfectPlay.QResolution.Continuation

def xorGate (l r o : Nat) : GateDecl := ⟨o,.read l false,.read r false,xor⟩

lemma xorClause_mem (l r o : Nat) (h : l ≠ r) (x y : Bool) :
    canonicalize (xclause l r o x y) ∈ (xorGate l r o).clauses := by
  let a : Nat → Bool := fun v => if v=l then x else y
  let d := xorGate l r o
  let row := rowOf d.names a
  have hm : canonicalize (d.rawClause row) ∈ d.clauses :=
    List.mem_map.2 ⟨row,rowOf_mem _ _,rfl⟩
  have hN : d.names = [l,r] := by simp [d,xorGate,GateDecl.names,h]
  have he : row = [⟨l,x⟩,⟨r,y⟩] := by simp [row,rowOf,hN,a,Ne.symm h]
  rw [he] at hm
  simpa [d,xorGate,xclause,GateDecl.rawClause,GateDecl.value,Ref.eval,assignmentOf,oppose,
    h,Ne.symm h] using hm

def Tree.root (n a offset : Nat) (t : Tree) : Nat :=
  match t with
  | .leaf => a
  | .node l r => n+offset+l.gates+r.gates

def Tree.defs (n a offset : Nat) (t : Tree) : List GateDecl :=
  match t with
  | .leaf => []
  | .node l r =>
    l.defs n a offset ++ r.defs n (a+l.leaves) (offset+l.gates) ++
      [xorGate (l.root n a offset) (r.root n (a+l.leaves) (offset+l.gates))
        (t.root n a offset)]

theorem Tree.leaves_pos (t : Tree) : 0 < t.leaves := by have := t.gates_leaves; omega

theorem Tree.root_band (n a off : Nat) (t : Tree) (hn : a+t.leaves ≤ n) :
    (a ≤ t.root n a off ∧ t.root n a off < a+t.leaves) ∨
      (n+off ≤ t.root n a off ∧ t.root n a off < n+off+t.gates) := by
  cases t with
  | leaf => left; simp [Tree.root,Tree.leaves]
  | node l r => right; simp [Tree.root,Tree.gates]; omega

lemma Tree.root_lt (n a off : Nat) (t : Tree) (hn : a+t.leaves ≤ n) :
    t.root n a off < n+(off+t.gates) := by
  rcases t.root_band n a off hn with h|h <;> omega

lemma Tree.child_roots_ne (n a off : Nat) (l r : Tree) (hn : a+l.leaves+r.leaves ≤ n) :
    l.root n a off ≠ r.root n (a+l.leaves) (off+l.gates) := by
  have hl := l.root_band n a off (by omega)
  have hr := r.root_band n (a+l.leaves) (off+l.gates) (by omega)
  rcases hl with hl|hl <;> rcases hr with hr|hr <;> omega

def mkXor {n g : Nat} (l r : Nat) (hl : l < n+g) (hr : r < n+g) : Gate (Fin n) g :=
  ⟨.wire (wireAt l hl) false,.wire (wireAt r hr) false,xor⟩

lemma mkXor_decl {n g : Nat} (l r : Nat) (hl : l < n+g) (hr : r < n+g) :
    (mkXor l r hl hr).compile = xorGate l r (n+g) := by
  simp [mkXor,Gate.compile,Operand.compile,xorGate]

lemma Circuit.cast_decls {n g g' : Nat} (c : Circuit (Fin n) g) (e : g=g') :
    (e ▸ c : Circuit (Fin n) g').decls = c.decls := by cases e; rfl

lemma Circuit.cast_depthBound {n g g' : Nat} (c : Circuit (Fin n) g) (e : g=g') (h : Nat) :
    (e ▸ c : Circuit (Fin n) g').depthBound h ↔ c.depthBound h := by cases e; rfl

def Circuit.depthAt {n g : Nat} (c : Circuit (Fin n) g) (v : Nat) : Nat :=
  if h : v < n+g then c.depth (wireAt v h) else 0

lemma Circuit.cast_depthAt {n g g' : Nat} (c : Circuit (Fin n) g) (e : g=g') (v : Nat) :
    (e ▸ c : Circuit (Fin n) g').depthAt v = c.depthAt v := by cases e; rfl

@[simp] lemma Circuit.depthAt_at {n g : Nat} (c : Circuit (Fin n) g) (w : Wire (Fin n) g) :
    c.depthAt (wireName w) = c.depth w := by
  simp [Circuit.depthAt,wireName_lt]

lemma Circuit.depthAt_input {n g : Nat} (c : Circuit (Fin n) g) (a : Nat) (ha : a < n) :
    c.depthAt a = 0 := by
  have h {j : Nat} (c : Circuit (Fin n) j) : c.depth (.inl ⟨a,ha⟩) = 0 := by
    induction c with
    | nil => rfl
    | snoc c e ih => exact ih
  exact (c.depthAt_at (.inl ⟨a,ha⟩)).trans (h c)

lemma Circuit.depthAt_snoc {n g : Nat} (c : Circuit (Fin n) g) (e : Gate (Fin n) g)
    (v : Nat) (hv : v < n+g) :
    (c.snoc e).depthAt v = c.depthAt v := by
  by_cases hi : v < n
  · rw [Circuit.depthAt_input _ _ hi,Circuit.depthAt_input _ _ hi]
  · have hj : v-n < g := by omega
    simp only [Circuit.depthAt, dite_eq_left hv,dite_eq_left (show v < n+(g+1) by omega),
      wireAt,dite_eq_right hi,Circuit.depth,wireSnoc]
    exact Fin.lastCases_castSucc (⟨v-n,hj⟩ : Fin g)

lemma Circuit.depthAt_mkXor {n g : Nat} (c : Circuit (Fin n) g) (l r : Nat)
    (hl : l < n+g) (hr : r < n+g) :
    (c.snoc (mkXor l r hl hr)).depthAt (n+g) = max (c.depthAt l) (c.depthAt r)+1 := by
  have he : wireName (.inr (Fin.last g) : Wire (Fin n) (g+1)) = n+g := rfl
  rw [← he,Circuit.depthAt_at]
  simp [Circuit.depth,mkXor,wireSnoc,Operand.depth,Circuit.depthAt,hl,hr]

theorem Circuit.snoc_bound {n g : Nat} (c : Circuit (Fin n) g) (e : Gate (Fin n) g) (h : Nat)
    (hc : c.depthBound h) (he : (c.snoc e).depthAt (n+g) ≤ h) :
    (c.snoc e).depthBound h := by
  intro w
  rcases w with i|j
  · exact hc (.inl i)
  · refine Fin.lastCases ?_ (fun i => ?_) j
    · exact (c.snoc e).depthAt_at (.inr (Fin.last g)) ▸ he
    · simpa [Circuit.depth,wireSnoc] using hc (.inr i)

/-- Compile an ordered tree into the static prefix. The old depth map is
preserved, which is needed when the second subtree follows the first. -/
theorem Tree.compile {n off : Nat} (t : Tree) (a h : Nat) (base : Circuit (Fin n) off)
    (ha : a+t.leaves ≤ n) (hb : base.depthBound h) (ht : t.depth ≤ h) :
    ∃ c : Circuit (Fin n) (off+t.gates),
      c.decls = base.decls ++ t.defs n a off ∧ c.depthBound h ∧
      c.depthAt (t.root n a off) = t.depth ∧
      ∀ v < n+off, c.depthAt v = base.depthAt v := by
  induction t generalizing off a with
  | leaf =>
    refine ⟨base,by simp [Tree.defs,Tree.gates],hb,?_,fun _ _ => rfl⟩
    exact base.depthAt_input a (by simp [Tree.leaves] at ha; omega)
  | node l r il ir =>
    have hla : a+l.leaves ≤ n := by simp only [Tree.leaves] at ha; omega
    have hra : a+l.leaves+r.leaves ≤ n := by simpa [Tree.leaves,Nat.add_assoc] using ha
    have hld : l.depth ≤ h := (le_max_left _ _).trans (Nat.le_of_succ_le ht)
    have hrd : r.depth ≤ h := (le_max_right _ _).trans (Nat.le_of_succ_le ht)
    obtain ⟨cl,hdl,hbl,hL,hkeepL⟩ := il a base hla hb hld
    obtain ⟨cr,hdr,hbr,hR,hkeepR⟩ := ir (a+l.leaves) cl hra hbl hrd
    let L := l.root n a off
    let R := r.root n (a+l.leaves) (off+l.gates)
    have hLt : L < n+(off+l.gates) := l.root_lt n a off hla
    let gate := mkXor L R (n := n) (g := off+l.gates+r.gates)
      (by omega) (r.root_lt n (a+l.leaves) (off+l.gates) hra)
    let ext := cr.snoc gate
    have de : (off+l.gates+r.gates)+1 = off+(l.node r).gates := by simp [Tree.gates,Nat.add_assoc]
    let c : Circuit (Fin n) (off+(l.node r).gates) := de ▸ ext
    have dec : ext.depthAt (n+(off+l.gates+r.gates)) = (l.node r).depth := by
      change (cr.snoc gate).depthAt _ = _
      dsimp only [gate]
      rw [Circuit.depthAt_mkXor,hkeepR _ hLt,hL,hR]
      rfl
    refine ⟨c,?_,?_,?_,fun v hv => ?_⟩
    · rw [Circuit.cast_decls,Circuit.decls,mkXor_decl,hdr,hdl]
      simp [Tree.defs,Tree.root,List.append_assoc,Nat.add_assoc,L,R]
    · apply (Circuit.cast_depthBound _ _ _).2
      exact cr.snoc_bound gate h hbr (dec ▸ ht)
    · rw [Circuit.cast_depthAt]
      simpa only [Tree.root,Nat.add_assoc] using dec
    · rw [Circuit.cast_depthAt]
      change (cr.snoc gate).depthAt v = base.depthAt v
      rw [cr.depthAt_snoc gate v (by omega),hkeepR v (by omega),hkeepL v hv]

abbrev Forest := List Tree

def Forest.leaves (ts : Forest) : Nat := (ts.map Tree.leaves).sum

def Forest.gates (ts : Forest) : Nat := (ts.map Tree.gates).sum

def Forest.defs (n : Nat) : Forest → Nat → Nat → List GateDecl
  | [],_,_ => []
  | t::ts,a,g => t.defs n a g ++ Forest.defs n ts (a+t.leaves) (g+t.gates)

def Forest.stages (n z : Nat) : Forest → Nat → Nat → List Stage
  | [],_,_ => []
  | t::ts,a,g => (t.root n a g,inputParityName z (a+t.leaves)) ::
    Forest.stages n z ts (a+t.leaves) (g+t.gates)

@[simp] lemma Forest.leaves_cons (t : Tree) (ts : Forest) :
    Forest.leaves (t::ts) = t.leaves + Forest.leaves ts := rfl

@[simp] lemma Forest.gates_cons (t : Tree) (ts : Forest) :
    Forest.gates (t::ts) = t.gates + Forest.gates ts := rfl

@[simp] lemma Forest.stage_count (ts : Forest) (n z a g : Nat) :
    (Forest.stages n z ts a g).length = ts.length := by
  induction ts generalizing a g <;> simp_all [Forest.stages]

theorem Forest.compile {n g : Nat} (ts : Forest) (a h : Nat) (base : Circuit (Fin n) g)
    (ha : a+Forest.leaves ts ≤ n) (hb : base.depthBound h) (ht : ∀ t ∈ ts, t.depth ≤ h) :
    ∃ c : Circuit (Fin n) (g+Forest.gates ts),
      c.decls = base.decls ++ Forest.defs n ts a g ∧ c.depthBound h := by
  induction ts generalizing g a with
  | nil => exact ⟨base,(List.append_nil _).symm,hb⟩
  | cons t ts ih =>
    have hta : a+t.leaves ≤ n := by simp only [Forest.leaves_cons] at ha; omega
    have htsa : a+t.leaves+Forest.leaves ts ≤ n := by simpa [Nat.add_assoc] using ha
    obtain ⟨ct,htd,htb,_,_⟩ := t.compile a h base hta hb (ht _ (by simp))
    obtain ⟨cs,hsd,hsb⟩ := ih (a+t.leaves) ct htsa htb (fun t ht' => ht t (by simp [ht']))
    have he : (g+t.gates)+Forest.gates ts = g+Forest.gates (t::ts) := by simp [Nat.add_assoc]
    refine ⟨he ▸ cs,?_, (Circuit.cast_depthBound _ _ _).2 hsb⟩
    rw [Circuit.cast_decls,hsd,htd]
    simp [Forest.defs,List.append_assoc]

theorem Forest.stage_root_band (ts : Forest) (n z a off : Nat) (ha : a+Forest.leaves ts ≤ n)
    (p : Stage) (hp : p ∈ Forest.stages n z ts a off) :
    (a ≤ p.1 ∧ p.1 < a+Forest.leaves ts) ∨ (n+off ≤ p.1 ∧ p.1 < n+off+Forest.gates ts) := by
  induction ts generalizing a off with
  | nil => simp [Forest.stages] at hp
  | cons t ts ih =>
    rcases List.mem_cons.1 hp with rfl|hp
    · change (a ≤ t.root n a off ∧ _) ∨ _
      have hla : a+t.leaves ≤ n := by simp only [Forest.leaves_cons] at ha; omega
      simp only [Forest.leaves_cons,Forest.gates_cons]
      rcases t.root_band n a off hla with h|h
      · exact Or.inl ⟨h.1,by omega⟩
      · exact Or.inr ⟨h.1,by omega⟩
    · have hra : a+t.leaves+Forest.leaves ts ≤ n := by simpa [Nat.add_assoc] using ha
      simp only [Forest.leaves_cons,Forest.gates_cons]
      rcases ih (a+t.leaves) (off+t.gates) hra hp with h|h
      · exact Or.inl ⟨by omega,by omega⟩
      · exact Or.inr ⟨by omega,by omega⟩

theorem Forest.stage_roots_distinct (ts : Forest) (n z a off : Nat) (ha : a+Forest.leaves ts ≤ n) :
    ((Forest.stages n z ts a off).map Prod.fst).Nodup := by
  induction ts generalizing a off with
  | nil => simp [Forest.stages]
  | cons t ts ih =>
    have hta : a+t.leaves ≤ n := by simp only [Forest.leaves_cons] at ha; omega
    have htsa : a+t.leaves+Forest.leaves ts ≤ n := by simpa [Nat.add_assoc] using ha
    refine List.nodup_cons.2 ⟨?_,ih _ _ htsa⟩
    intro h
    obtain ⟨p,hp,he⟩ := List.mem_map.1 h
    have hb := Forest.stage_root_band ts n z (a+t.leaves) (off+t.gates) htsa p hp
    rw [he] at hb
    rcases t.root_band n a off hta with ht|ht <;> rcases hb with hb|hb <;> omega

end QParity
