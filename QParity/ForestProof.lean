module

public import QParity.ForestSyntax

@[expose] public section

namespace QParity

open ChessPerfectPlay.QResolution

structure IntervalContext (F : Formula) (p : List Clause) (n z : Nat) where
  input_le : n ≤ z
  earlyEx : ∀ v < z, quantifier? F v = some .ex
  lateEx : ∀ v, z < v → v < z+n → quantifier? F v = some .ex
  base : ∀ i, 0 < i → i < n → ∀ s t,
    Available p (xclause (inputParityName z i) i (inputParityName z (i+1)) s t)

theorem IntervalContext.mono {F : Formula} {p q : List Clause} {n z : Nat}
    (C : IntervalContext F p n z) (h : p.IsPrefix q) : IntervalContext F q n z where
  input_le := C.input_le
  earlyEx := C.earlyEx
  lateEx := C.lateEx
  base := fun i hi hn s t => (C.base i hi hn s t).mono h

/-- The first singleton is a definitional identity. The first longer
interval is equality with a late variable. Other intervals are XORs. -/
def IntervalLink (p : List Clause) (z a e u : Nat) : Prop :=
  if a = 0 then
    if e = 1 then True
    else ∀ t, Available p [⟨u,!t⟩,⟨inputParityName z e,t⟩]
  else ∀ s t, Available p (xclause (inputParityName z a) u (inputParityName z e) s t)

lemma IntervalLink.mono {p q : List Clause} {z a e u : Nat} (h : p.IsPrefix q)
    (hlink : IntervalLink p z a e u) : IntervalLink q z a e u := by
  by_cases ha : a=0
  · by_cases he : e=1
    · simp [IntervalLink,ha,he]
    · have hl : ∀ t, Available p [⟨u,!t⟩,⟨inputParityName z e,t⟩] := by
        simpa [IntervalLink,ha,he] using hlink
      simpa [IntervalLink,ha,he] using fun t => (hl t).mono h
  · have hl : ∀ s t, Available p (xclause (inputParityName z a) u (inputParityName z e) s t) := by
      simpa [IntervalLink,ha] using hlink
    simpa [IntervalLink,ha] using fun s t => (hl s t).mono h

lemma intervalLeaf {F : Formula} {p : List Clause} {n z : Nat}
    (C : IntervalContext F p n z) (a : Nat) (ha : a < n) :
    IntervalLink p z a (a+1) a := by
  by_cases hz : a=0
  · simp [IntervalLink,hz]
  · simpa [IntervalLink,hz] using C.base a (by omega) ha

/-- The three clauses used for the internal XOR node are matrix clauses. -/
lemma Tree.gate_available (l r o : Nat) (h : l ≠ r) (s t : Bool) (p : List Clause)
    (haveGate : ∀ cl ∈ (xorGate l r o).clauses, cl ∈ p) :
    Available p [⟨l,!s⟩,⟨r,xor s t⟩,⟨o,!t⟩] := by
  have h' : xor s (!(xor s t)) = !t := by cases s <;> cases t <;> decide
  simpa [Available,xclause,h'] using
    haveGate _ (xorClause_mem l r o h s (!(xor s t)))

theorem intervalJoin {F : Formula} {p : List Clause} {n z : Nat}
    (C : IntervalContext F p n z) (a c b l r u : Nat)
    (ha : a < c) (hc : c < b) (hb : b ≤ n)
    (hl : l < z) (hr : r < z) (hu : u < z)
    (hlr : l ≠ r) (hlu : l ≠ u) (hru : r ≠ u)
    (haNames : 0 < a → a = 1 → l ≠ 0 ∧ r ≠ 0 ∧ u ≠ 0)
    (hcName : c = 1 → l = 0)
    (left : IntervalLink p z a c l) (right : IntervalLink p z c b r)
    (gate : ∀ cl ∈ (xorGate l r u).clauses, cl ∈ p) :
    Extend F p 20 0 (fun q => IntervalLink q z a b u) := by
  let d := inputParityName z a
  let e := inputParityName z c
  let f := inputParityName z b
  have hb2 : 1 < b := by omega
  have hf : f = z+(b-1) := by simp [f,inputParityName,show ¬ b ≤ 1 by omega]
  have hzf : z < f := by omega
  have hleft (s t : Bool) : Available p [⟨l,!s⟩,⟨r,xor s t⟩,⟨u,!t⟩] :=
    Tree.gate_available _ _ _ hlr s t _ gate
  have hright (s t : Bool) : Available p (xclause e r f s t) := by
    have h : ∀ s t, Available p (xclause e r f s t) := by
      simpa [IntervalLink,show c ≠ 0 by omega,e,f] using right
    exact h s t
  let row (s t : Bool) := (⟨u,!t⟩ :: ⟨f,xor (if a=0 then false else s) t⟩ ::
    if a=0 then [] else [⟨d,!s⟩] : Clause)
  let comb := basisBits.flatMap (fun s => basisBits.map (fun t => (s,t)))
  have each (st : Bool × Bool) (q : List Clause) (hq : p.IsPrefix q) :
      Extend F q 5 0 (fun r => Available r (row st.1 st.2)) := by
    rcases st with ⟨s,t⟩
    by_cases hzero : a=0
    · by_cases hc1 : c=1
      · have hle : e=l := by simp [e,inputParityName,hc1,hcName hc1]
        have h := bridge_at_first_leaf F q l r u f t
          (by simp [hlr,hlu,hru,show l ≠ f by omega,show r ≠ f by omega,show u ≠ f by omega])
          (C.earlyEx l hl) (C.earlyEx r hr)
          (fun s t => by simpa [hle] using (hright s t).mono hq)
          (fun s => (hleft s t).mono hq)
        simpa [row,hzero] using h.append_goal (by decide : 3 ≤ 5) (le_refl 0)
      · have he : e = z+(c-1) := by simp [e,inputParityName,show ¬ c ≤ 1 by omega]
        have hqr : quantifier? F e = some .ex := C.lateEx e (by omega) (by omega)
        have he' : e ≠ f := by omega
        have hjoin (s : Bool) (q' : List Clause) (hqq : q.IsPrefix q') :
            Extend F q' 1 0 (fun q'' => Available q''
              [⟨l,!s⟩,⟨r,!(xor s t)⟩,⟨f,xor false t⟩]) := by
          refine bridge_join F q' [] l r f e false t s ?_ hqr ?_ ?_
          · simp [show e ≠ l by omega,show e ≠ r by omega,he',hlr,show l ≠ f by omega,show r ≠ f by omega]
          · have hh : Available p [⟨l,!s⟩,⟨e,s⟩] := by
              have h : ∀ s, Available p [⟨l,!s⟩,⟨e,s⟩] := by simpa [IntervalLink,hzero,hc1,e] using left
              exact h s
            exact (hh.mono (hq.trans hqq)).reorder (fun v => by simp [or_comm])
          · exact (hright _ _).mono (hq.trans hqq)
        have hh := bridge_core F q [] l r u f false t 1
          (by simp [hlr,hlu,hru,show l ≠ f by omega,show r ≠ f by omega,show u ≠ f by omega])
          (C.earlyEx l hl) (C.earlyEx r hr) hjoin (fun s => (hleft s t).mono hq)
        simpa [row,hzero] using hh
    · have he : e = z+(c-1) := by simp [e,inputParityName,show ¬ c ≤ 1 by omega]
      have hqr : quantifier? F e = some .ex := C.lateEx e (by omega) (by omega)
      have hdz : d ≠ l ∧ d ≠ r ∧ d ≠ u ∧ d ≠ e ∧ d ≠ f := by
        by_cases ha1 : a=1
        · have hda : d=0 := by simp [d,inputParityName,ha1]
          obtain ⟨h₁,h₂,h₃⟩ := haNames (by omega) ha1
          exact ⟨by omega,by omega,by omega,by omega,by omega⟩
        · have hda : d=z+(a-1) := by simp [d,inputParityName,show ¬ a ≤ 1 by omega]
          exact ⟨by omega,by omega,by omega,by omega,by omega⟩
      have hjoin (v : Bool) (q' : List Clause) (hqq : q.IsPrefix q') :
          Extend F q' 1 0 (fun q'' => Available q''
            [⟨l,!v⟩,⟨r,!(xor v t)⟩,⟨f,xor s t⟩,⟨d,!s⟩]) := by
        refine bridge_join F q' [⟨d,!s⟩] l r f e s t v ?_ hqr ?_ ?_
        · simp [show e ≠ l by omega,show e ≠ r by omega,show e ≠ f by omega,
            hlr,show l ≠ f by omega,show r ≠ f by omega,
            Ne.symm hdz.1,Ne.symm hdz.2.1,Ne.symm hdz.2.2.2.1,Ne.symm hdz.2.2.2.2]
        · have hh : Available p (xclause d l e s v) := by
            have h : ∀ s v, Available p (xclause d l e s v) := by simpa [IntervalLink,hzero,d,e] using left
            exact h s v
          exact (hh.mono (hq.trans hqq)).reorder (fun w => by simp [xclause,or_assoc,or_left_comm,or_comm])
        · exact (hright _ _).mono (hq.trans hqq)
      have hh := bridge_core F q [⟨d,!s⟩] l r u f s t 1
        (by simp [hlr,hlu,hru,show l ≠ f by omega,show r ≠ f by omega,show u ≠ f by omega,
          Ne.symm hdz.1,Ne.symm hdz.2.1,Ne.symm hdz.2.2.1,Ne.symm hdz.2.2.2.2])
        (C.earlyEx l hl) (C.earlyEx r hr) hjoin (fun s => (hleft s t).mono hq)
      simpa [row,hzero] using hh
  have h := Extend.each (F := F) (p := p) comb 5 0 (fun st q => Available q (row st.1 st.2))
    (fun _ _ _ h => Available.mono h) (fun st _ => each st)
  have hcomb (s t : Bool) : (s,t) ∈ comb := by cases s <;> cases t <;> decide
  have hlen : comb.length = 4 := by decide
  rw [hlen] at h
  refine h.weaken (le_refl _) (le_refl _) (fun q he => ?_)
  by_cases hzero : a=0
  · simp only [IntervalLink,hzero,ite_true,show b ≠ 1 by omega,ite_false]
    intro t
    simpa [row,hzero,f] using he (false,t) (hcomb false t)
  · simp only [IntervalLink,hzero,ite_false]
    intro s t
    exact (he (s,t) (hcomb s t)).reorder
      (fun v => by simp [row,xclause,hzero,d,f,or_comm,or_left_comm])

theorem Tree.links {F : Formula} {p : List Clause} {n z : Nat}
    (C : IntervalContext F p n z) (a off : Nat) (t : Tree) (ha : a+t.leaves ≤ n)
    (ho : n+off+t.gates ≤ z)
    (gates : ∀ d ∈ t.defs n a off, ∀ cl ∈ d.clauses, cl ∈ p) :
    Extend F p (20*t.gates) 0 (fun q => IntervalLink q z a (a+t.leaves) (t.root n a off)) := by
  induction t generalizing p a off with
  | leaf =>
    exact Extend.pure (intervalLeaf C a (by simp [Tree.leaves] at ha; omega))
  | node l r il ir =>
    let m := a+l.leaves
    let b := m+r.leaves
    let x := l.root n a off
    let y := r.root n m (off+l.gates)
    let u := (l.node r).root n a off
    have ha' : a < m := by have := l.leaves_pos; omega
    have hm : m < b := by have := r.leaves_pos; omega
    have hb : b ≤ n := by simpa [b,m,Tree.leaves,Nat.add_assoc] using ha
    have ho' : n+off+l.gates+r.gates+1 ≤ z := by simpa [Tree.gates,Nat.add_assoc] using ho
    have hx : x < n+off+l.gates := by simpa [x,Nat.add_assoc] using l.root_lt n a off (by omega)
    have hy : y < n+off+l.gates+r.gates := by
      simpa [y,Nat.add_assoc] using r.root_lt n m (off+l.gates) hb
    have hu : u = n+off+l.gates+r.gates := rfl
    have hgate : ∀ d ∈ l.defs n a off ++ r.defs n m (off+l.gates) ++ [xorGate x y u],
      ∀ cl ∈ d.clauses, cl ∈ p := gates
    have e := (il C a off (by omega) (by omega)
      (fun d hd cl hc => hgate d (by simp [hd]) cl hc)).bind (fun q hp hl =>
      (ir (C.mono hp) m (off+l.gates) hb (by omega)
        (fun d hd cl hc => hp.sublist.subset (hgate d (by simp [hd]) cl hc))).bind
        (fun q' hqq hr => intervalJoin (C.mono (hp.trans hqq)) a m b x y u ha' hm hb
          (by omega) (by omega) (by omega) (Tree.child_roots_ne n a off l r hb)
          (by omega) (by omega)
          (fun _ hae => by
            have hlb := l.root_band n a off (by omega)
            have hrb := r.root_band n m (off+l.gates) hb
            rcases hlb with hlb|hlb <;> rcases hrb with hrb|hrb <;> omega)
          (fun he => by
            have hsize : l.leaves = 1 := by omega
            cases l with
            | leaf => change a = 0; omega
            | node ll lr => have := ll.leaves_pos; have := lr.leaves_pos;
                            simp only [Tree.leaves] at hsize; omega)
          (hl.mono hqq) hr (fun cl hc => (hp.trans hqq).sublist.subset
            (hgate _ (by simp) cl hc))))
    convert e using 1
    · simp [Tree.gates]; omega
    · simp [Tree.leaves,b,m,u,Nat.add_assoc]

def Forest.linksReady (p : List Clause) (n z : Nat) :
    Forest → Nat → Nat → Prop
  | [],_,_ => True
  | t::ts,a,g => IntervalLink p z a (a+t.leaves) (t.root n a g) ∧
      Forest.linksReady p n z ts (a+t.leaves) (g+t.gates)

lemma Forest.linksReady_mono {p q : List Clause} {n z : Nat} (ts : Forest) (a g : Nat)
    (hpp : p.IsPrefix q) (hm : Forest.linksReady p n z ts a g) :
    Forest.linksReady q n z ts a g := by
  induction ts generalizing a g with
  | nil => trivial
  | cons t ts ih => exact ⟨hm.1.mono hpp,ih _ _ hm.2⟩

theorem Forest.linkProof {F : Formula} {p : List Clause} {n z : Nat}
    (C : IntervalContext F p n z) (ts : Forest) (a g : Nat)
    (ha : a+Forest.leaves ts ≤ n) (hg : n+g+Forest.gates ts ≤ z)
    (gates : ∀ d ∈ Forest.defs n ts a g, ∀ cl ∈ d.clauses, cl ∈ p) :
    Extend F p (20*Forest.gates ts) 0 (fun q => Forest.linksReady q n z ts a g) := by
  induction ts generalizing p a g with
  | nil => exact Extend.pure (by trivial)
  | cons t ts ih =>
    have hta : a+t.leaves+Forest.leaves ts ≤ n := by simpa [Nat.add_assoc] using ha
    have htg : n+(g+t.gates)+Forest.gates ts ≤ z := by simpa [Nat.add_assoc] using hg
    have h := (Tree.links C a g t (by omega) (by omega) (fun d hd cl hc => gates d
      (List.mem_append_left _ hd) cl hc)).bind (fun q hp hqt =>
      (ih (C.mono hp) _ _ hta htg (fun d hd cl hc =>
        hp.sublist.subset (gates d (List.mem_append_right _ hd) cl hc))).bind
        (l' := 0) (r' := 0) (fun r hqr hts =>
          Extend.pure (goal := fun r => Forest.linksReady r n z (t::ts) a g)
            ⟨hqt.mono hqr,hts⟩))
    simpa [Nat.mul_add] using h

lemma Forest.linksReady_stepLinks {p : List Clause} {n z : Nat} (ts : Forest) (a g : Nat)
    (ha : 0 < a) (h : Forest.linksReady p n z ts a g) :
    stepLinks p (inputParityName z a) (Forest.stages n z ts a g) := by
  induction ts generalizing a g with
  | nil => trivial
  | cons t ts ih =>
    have hf := t.leaves_pos
    refine ⟨?_, ih _ _ (by omega) h.2⟩
    have hh := h.1
    simpa [IntervalLink,show a ≠ 0 by omega] using hh

lemma Forest.stages_end (ts : Forest) (n z a g : Nat) :
    endOf (inputParityName z a) (Forest.stages n z ts a g) = inputParityName z (a+Forest.leaves ts) := by
  induction ts generalizing a g with
  | nil => rfl
  | cons t ts ih => simpa only [Forest.stages,endOf,Forest.leaves_cons,Nat.add_assoc] using ih (a+t.leaves) (g+t.gates)

lemma Forest.stages_increasing (ts : Forest) (n z a g : Nat) (ha : 0 < a)
    (hz : 0 < z) : increasingEnd (inputParityName z a) (Forest.stages n z ts a g) := by
  induction ts generalizing a g with
  | nil => trivial
  | cons t ts ih =>
    have ht := t.leaves_pos
    refine ⟨?_,ih _ _ (by omega)⟩
    by_cases h : a ≤ 1
    · simp [inputParityName,h,show ¬ a+t.leaves ≤ 1 by omega]
      omega
    · simp [inputParityName,h,show ¬ a+t.leaves ≤ 1 by omega]
      omega

lemma Forest.stages_endpoints (ts : Forest) (n z a g : Nat) (ha : 0 < a)
    (hb : a+Forest.leaves ts ≤ n) (p : Stage) (hp : p ∈ Forest.stages n z ts a g) :
    z < p.2 ∧ p.2 < z+n := by
  induction ts generalizing a g with
  | nil => simp [Forest.stages] at hp
  | cons t ts ih =>
    have ht := t.leaves_pos
    have hta : a+t.leaves+Forest.leaves ts ≤ n := by simpa [Nat.add_assoc] using hb
    rcases List.mem_cons.1 hp with rfl | hp
    · simp [inputParityName,show ¬ a+t.leaves ≤ 1 by omega]
      omega
    · exact ih _ _ (by omega) hta hp

end QParity
