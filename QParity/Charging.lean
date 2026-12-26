module

public import QParity.Encoding

@[expose] public noncomputable section

namespace QParity

open ChessPerfectPlay.QResolution ChessPerfectPlay.QResolution.Continuation

lemma GateDecl.clauses_length (d : GateDecl) : d.clauses.length = 2^d.names.length := by
  simp only [GateDecl.clauses,List.length_map]
  generalize d.names = ns
  induction ns with
  | nil => decide
  | cons i is ih => simp [rows,basisBits,ih,pow_succ,Nat.mul_two]

lemma clauses_names (d : GateDecl) (cl : Clause) (hc : cl ∈ d.clauses) (l : Literal) (hl : l ∈ cl) :
    l.var ∈ d.names ∨ l.var = d.out := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.1 hc
  obtain ⟨v,hv,he⟩ := List.mem_map.1 hl
  have hlv : l.var = v := (congrArg Literal.var he).symm
  obtain ⟨u, hu, huv⟩ := (mem_sortedVars _ _).1 hv
  change u ∈ d.rawClause r at hu
  rw [hlv,← huv]
  rcases List.mem_append.1 hu with h | h
  · obtain ⟨w,hw,rfl⟩ := List.mem_map.1 h
    left
    rw [← row_names hr]
    change w.var ∈ r.map Literal.var
    exact List.mem_map_of_mem hw
  · right
    obtain rfl : u = ⟨d.out,d.value (assignmentOf r)⟩ := by simpa using h
    rfl

lemma encode_vars {n g q : Nat} (c : Circuit (Fin n) g) (extra : Circuit (Fin (n+g+n)) q)
    (hn : 2 ≤ n) : (encode c extra).variables = List.range (n+g+n+q) := by
  simp only [Formula.variables,encode,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rw [← List.append_assoc, ← List.range_succ, List.range_eq_range']
  have hh := List.range'_append (s := 0) (m := n+g+1) (n := n-1+q) (step := 1)
  simp only [one_mul,zero_add] at hh
  rw [hh, List.range_eq_range']
  congr 1
  omega

lemma encode_wellFormed {n g q : Nat} (c : Circuit (Fin n) g)
    (extra : Circuit (Fin (n+g+n)) q) (hn : 2 ≤ n) : wellFormed (encode c extra) = true := by
  have hc : ∀ d, d ∈ c.decls → d.out < n+g+n+q ∧ ∀ v ∈ d.names, v < n+g+n+q := by
    intro d hd
    obtain ⟨ho,hi⟩ := c.decls_names d hd
    exact ⟨by omega,fun v hv => (hi v hv).trans (by omega)⟩
  have hb : ∀ d, d ∈ baseDecls n (n+g) → d.out < n+g+n+q ∧ ∀ v ∈ d.names, v < n+g+n+q := by
    intro d hd
    obtain ⟨ho,hi⟩ := baseDecls_names (z := n+g) (by omega) d hd
    exact ⟨by omega,fun v hv => (hi v hv).trans (by omega)⟩
  have hx : ∀ d, d ∈ extra.decls → d.out < n+g+n+q ∧ ∀ v ∈ d.names, v < n+g+n+q := by
    intro d hd
    obtain ⟨ho,hi⟩ := extra.decls_names d hd
    exact ⟨ho,fun v hv => (hi v hv).trans ho⟩
  have hgate (d : GateDecl) (cl : Clause) (hc : cl ∈ d.clauses)
      (ho : d.out < n+g+n+q) (hi : ∀ v ∈ d.names, v < n+g+n+q) :
      (canonical cl && cl.all (fun l => l.var ∈ (encode c extra).variables)) = true := by
    refine Bool.and_eq_true_iff.2 ⟨d.clauses_canonical hc,List.all_eq_true.2 ?_⟩
    intro l hl
    rw [encode_vars c extra hn]
    apply decide_eq_true
    apply List.mem_range.2
    rcases clauses_names d cl hc l hl with hi'|he
    · exact hi _ hi'
    · simpa [he] using ho
  have he : inputParityName (n+g) n = n+g+(n-1) := by
    simp [inputParityName,show ¬ n ≤ 1 by omega]
  have hvar := encode_vars c extra hn
  simp only [wellFormed, Bool.and_eq_true]
  refine ⟨⟨⟨?_,?_⟩,decide_eq_true (by rw [hvar]; exact List.nodup_range)⟩,?_⟩
  · simp [encode, show n ≠ 0 by omega,show n-1 ≠ 0 by omega]
  · rfl
  · apply List.all_eq_true.2
    intro cl hm
    change cl ∈ (c.decls.flatMap GateDecl.clauses ++ (baseDecls n (n+g)).flatMap GateDecl.clauses ++
      outputClauses n (n+g)) ++ extra.decls.flatMap GateDecl.clauses at hm
    rcases List.mem_append.1 hm with h | h
    · rcases List.mem_append.1 h with h | h
      · rcases List.mem_append.1 h with h | h
        · obtain ⟨d,hd,hcl⟩ := List.mem_flatMap.1 h
          exact hgate d cl hcl (hc _ hd).1 (hc _ hd).2
        · obtain ⟨d,hd,hcl⟩ := List.mem_flatMap.1 h
          exact hgate d cl hcl (hb _ hd).1 (hb _ hd).2
      · rcases List.mem_cons.1 h with rfl | h
        · simp [canonical,hvar,he,show n+g < n+g+(n-1) by omega,
            show n+g < n+g+n+q by omega,show n+g+(n-1)<n+g+n+q by omega]
        · obtain rfl : cl = [⟨n+g,false⟩,⟨inputParityName (n+g) n,false⟩] := by
            simpa [outputClauses] using h
          simp [canonical,hvar,he,show n+g < n+g+(n-1) by omega,
            show n+g < n+g+n+q by omega,show n+g+(n-1)<n+g+n+q by omega]
    · obtain ⟨d,hd,hcl⟩ := List.mem_flatMap.1 h
      exact hgate d cl hcl (hx _ hd).1 (hx _ hd).2

lemma baseGate_names (n z j : Nat) (hz : n ≤ z) (hj : j < n-1) :
    (baseGate z j).names.length = 2 := by
  have hd : inputParityName z (j+1) ≠ j+1 := by
    simp only [inputParityName]
    split <;> omega
  simp [baseGate,GateDecl.names,hd]

lemma baseClauseCount (n z : Nat) (hz : n ≤ z) :
    ((baseDecls n z).flatMap GateDecl.clauses).length = 4*(n-1) := by
  rw [baseDecls,List.length_flatMap,List.map_map]
  have hl (l : List Nat) (h : ∀ j ∈ l, j < n-1) :
      (l.map (fun j => (baseGate z j).clauses.length)).sum = 4*l.length := by
    induction l with
    | nil => simp
    | cons j l ih =>
      have hh := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      rw [hh,GateDecl.clauses_length,baseGate_names _ _ _ hz (h _ (by simp))]
      omega
  exact (hl (List.range (n-1)) (fun j h => List.mem_range.1 h)).trans (by simp)

lemma reduction_le_charge (F : Formula) (s : List Step) :
    reductionCount s ≤ chargedLines F s := by
  apply Nat.le_trans _ (Nat.le_add_left _ _)
  unfold reductionCount
  induction s with
  | nil => simp
  | cons a s ih =>
    cases a <;> simp_all [List.filter_cons,Step.isReduction,Step.isInference]
    omega

theorem encoded_charged_lower {n g q k h : Nat} (c : Circuit (Fin n) g)
    (extra : Circuit (Fin (n+g+n)) q) (hn : 2 ≤ n) (hg : g ≤ k) (hd : ∀ w, c.depth w ≤ h)
    (s : List Step) (hv : verify (encode c extra) s = true) :
    4*n-2 ≤ chargedLines (encode c extra) s ∧
      2^threshold n k h ≤ (chargedLines (encode c extra) s)^3 := by
  refine ⟨?_,(encoded_lower c extra hn hg hd s hv).trans
    (Nat.pow_le_pow_left (reduction_le_charge (encode c extra) s) _)⟩
  simp only [chargedLines,encode,List.length_append,baseClauseCount n (n+g) (Nat.le_add_right _ _),
    outputClauses,List.length_cons,List.length_nil]
  omega

end QParity
