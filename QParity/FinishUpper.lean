module

public import QParity.ForestProof

@[expose] public section

namespace QParity

open ChessPerfectPlay.QResolution ChessPerfectPlay.QResolution.Continuation

/-- Close two initial branches, retaining the shared parent trace. -/
theorem closePair {F : Formula} {p : List Clause} {l r x : Nat} {g : Clause}
    (qx : quantifier? F x = some .ex) (hf : ∀ a ∈ g, a.var ≠ x)
    (hg : (g.map Literal.var).Nodup)
    (branch : ∀ b q, p.IsPrefix q → Extend F q l r (fun r' => Available r' (⟨x,b⟩::g))) :
    Extend F p (2*l+1) (2*r) (fun r' => Available r' g) := by
  have h := (branch false p List.prefix_rfl).bind (fun q hp h₀ =>
    (branch true q hp).bind (fun q' hqq h₁ => merge_guards F q' x g qx hf hg (h₀.mono hqq) h₁))
  convert h using 1 <;> omega

theorem Forest.tailGuard {F : Formula} {p : List Clause} {n z : Nat}
    (C : IntervalContext F p n z) (P : GuardPrefix F z)
    (ts : Forest) (a off : Nat) (ha : 1 < a) (hn : a+Forest.leaves ts = n)
    (hg : n+off+Forest.gates ts ≤ z) (g : Clause) (bit : Bool)
    (nameSafe : (g.map Literal.var ++ (Forest.stages n z ts a off).map Prod.fst).Nodup)
    (guardEarly : ∀ l ∈ g, l.var < z)
    (links : Forest.linksReady p n z ts a off)
    (start : Available p (endpointGuard (inputParityName z a) bit g))
    (ends : ∀ b, Available p [⟨z,b⟩,⟨inputParityName z n,b⟩]) :
    Extend F p (guardCost ts.length) (2^ts.length) (fun q => Available q g) := by
  have ep : inputParityName z a = z+(a-1) := by simp [inputParityName,show ¬ a ≤ 1 by omega]
  have h := guardProof F z P p (Forest.stages n z ts a off) (inputParityName z a) g bit
    (by omega) (C.lateEx _ (by omega) (by omega))
    (fun st h => by
      obtain ⟨ha,hb⟩ := Forest.stages_endpoints ts n z a off (by omega) (by omega) st h
      exact C.lateEx _ ha hb)
    (Forest.stages_increasing ts n z a off (by omega) (by omega))
    ⟨nameSafe,guardEarly,fun st h => by
      have hh := Forest.stage_root_band ts n z a off (by omega) st h
      rcases hh with hh|hh <;> omega⟩
    start (Forest.linksReady_stepLinks ts a off (by omega) links)
    (by simpa only [Forest.stages_end,hn])
  simpa using h

/-- The guard phase consumes the balanced forest's complete endpoint links.
A first singleton uses the next XOR gate as the seed. -/
theorem Forest.finish {F : Formula} {p : List Clause} {n z : Nat}
    (C : IntervalContext F p n z) (P : GuardPrefix F z) (ts : Forest)
    (hn : 2 ≤ n) (ha : Forest.leaves ts = n) (hg : n+Forest.gates ts ≤ z)
    (links : Forest.linksReady p n z ts 0 0)
    (ends : ∀ b, Available p [⟨z,b⟩,⟨inputParityName z n,b⟩]) :
    Extend F p (5*2^ts.length) (2^ts.length) (fun q => Available q []) := by
  rcases ts with _ | ⟨t,ts⟩
  · change 0 = n at ha; omega
  have hnames := Forest.stage_roots_distinct (t::ts) n z 0 0 (by omega)
  simp only [Forest.leaves_cons, Forest.gates_cons] at ha hg
  have h₁ : t.root n 0 0 < z := (t.root_lt n 0 0 (by omega)).trans_le (by omega)
  by_cases hfirst : t.leaves=1
  · cases t with
    | node l r =>
      have := l.leaves_pos
      have := r.leaves_pos
      simp only [Tree.leaves] at hfirst
      omega
    | leaf =>
      rcases ts with _ | ⟨t,ts⟩
      · change 1=n at ha; omega
      simp only [Tree.leaves, Tree.gates, Forest.gates_cons, Forest.leaves_cons] at ha hg
      simp only [Forest.stages,List.map_cons,Tree.leaves,Tree.root,Tree.gates,Nat.zero_add] at hnames
      change ((0 : Nat) :: t.root n 1 0 :: (Forest.stages n z ts (1+t.leaves) t.gates).map Prod.fst).Nodup at hnames
      have htx := t.root_lt n 1 0 (by omega)
      have hbound : t.root n 1 0 < z := htx.trans_le (by omega)
      have ht := t.leaves_pos
      have hne : t.root n 1 0 ≠ 0 := fun e => by
        have := List.nodup_cons.1 hnames
        exact this.1 (by simp [e])
      have hlink : ∀ s b, Available p (xclause 0 (t.root n 1 0) (inputParityName z (1+t.leaves)) s b) := by
        have hb : IntervalLink p z 1 (1+t.leaves) (t.root n 1 0) := by simpa only [Forest.linksReady,Tree.leaves,Tree.gates,Nat.zero_add] using links.2.1
        simpa [IntervalLink,inputParityName,show ¬ 1+t.leaves ≤ 1 by omega] using hb
      have hpair (s : Bool) (q : List Clause) (hp : p.IsPrefix q) :
          Extend F q (2*guardCost ts.length+1) (2*2^ts.length) (fun r => Available r [⟨0,s⟩]) := by
        apply closePair (C.earlyEx _ hbound) (by simp [Ne.symm hne]) (by simp)
        intro b q' hqq
        have hn' : (t.root n 1 0 :: 0 :: (Forest.stages n z ts (1+t.leaves) t.gates).map Prod.fst).Nodup :=
          (List.Perm.swap 0 (t.root n 1 0) _).nodup_iff.2 hnames
        refine Forest.tailGuard (C.mono (hp.trans hqq)) P ts _ _ (by omega) (by omega) (by omega)
          [⟨t.root n 1 0,b⟩,⟨0,s⟩] (xor (!s) (!b)) hn' ?_ ?_ ?_ ?_
        · intro l hl
          simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
          rcases hl with rfl|rfl
          · exact hbound
          · change 0 < z; omega
        · have hts : Forest.linksReady p n z ts (1+t.leaves) t.gates := by simpa only [Forest.linksReady,Tree.leaves,Tree.gates,Nat.zero_add] using links.2.2
          exact Forest.linksReady_mono ts _ _ (hp.trans hqq) hts
        · have hstart := (hlink (!s) (!b)).mono (hp.trans hqq)
          exact hstart.reorder (fun l => by simp [xclause,endpointGuard,or_comm,or_left_comm])
        · exact fun b => (ends b).mono (hp.trans hqq)
      have hp := closePair (g := []) (C.earlyEx 0 (by omega)) (by simp) (by simp) hpair
      apply hp.append_goal
      · simp only [List.length_cons,pow_succ]
        have hh := guardCost_exact ts.length
        omega
      · simp only [List.length_cons,pow_succ]
        omega
  · have ht := t.leaves_pos
    have hh : ∀ b, Available p [⟨t.root n 0 0,!b⟩,⟨inputParityName z t.leaves,b⟩] := by
      have hhead : IntervalLink p z 0 t.leaves (t.root n 0 0) := by simpa only [Forest.linksReady,Nat.zero_add] using links.1
      simpa [IntervalLink,hfirst] using hhead
    have one (bit : Bool) (q : List Clause) (hp : p.IsPrefix q) :
        Extend F q (guardCost ts.length) (2^ts.length)
          (fun r => Available r [⟨t.root n 0 0,bit⟩]) := by
      refine Forest.tailGuard (C.mono hp) P ts t.leaves t.gates (by omega) (by omega) (by omega)
        [⟨t.root n 0 0,bit⟩] (!bit) (by simpa only [Forest.stages,List.map_cons,Prod.fst,List.cons_append,List.map_nil,List.nil_append,Nat.zero_add] using hnames) ?_ ?_ ?_ (fun b => (ends b).mono hp)
      · intro l hl
        obtain rfl : l = ⟨t.root n 0 0,bit⟩ := by simpa using hl
        exact h₁
      · have htail : Forest.linksReady p n z ts t.leaves t.gates := by simpa only [Forest.linksReady,Nat.zero_add] using links.2
        exact Forest.linksReady_mono ts _ _ hp htail
      · exact ((hh (!bit)).mono hp).reorder (fun v => by simp [endpointGuard,or_comm])
    have h := closePair (g := []) (C.earlyEx _ h₁) (by simp) (by simp) one
    apply h.append_goal
    · simp only [List.length_cons,pow_succ]
      have hh := guardCost_exact ts.length
      omega
    · simp only [List.length_cons,pow_succ]
      omega

end QParity
