module

public import QParity.FinishUpper

@[expose] public section

namespace QParity

open ChessPerfectPlay.QResolution ChessPerfectPlay.QResolution.Continuation

lemma init_exact (F : Formula) (hWF : wellFormed F = true) :
    ∃ s : List Step, s.length = F.matrix.length ∧ reductionCount s = 0 ∧
      verifySteps F s [] = some F.matrix := by
  have hc (c : Clause) (h : c ∈ F.matrix) : canonical c = true :=
    ((Bool.and_eq_true_iff.1 ((List.all_eq_true.1 (Bool.and_eq_true_iff.1 hWF).2) c h))).1
  have h (cs : List Clause) (hcs : ∀ c ∈ cs, c ∈ F.matrix) :
      ∃ s : List Step, s.map Step.result = cs ∧ reductionCount s = 0 ∧
        ∀ step ∈ s, verifyStep F [] step = some step.result := by
    induction cs with
    | nil => exact ⟨[],rfl,rfl,by simp⟩
    | cons c cs ih =>
      obtain ⟨s,hs,hr,hv⟩ := ih (fun c h => hcs c (List.mem_cons_of_mem _ h))
      obtain ⟨i,hi⟩ := List.mem_iff_getElem?.1 (hcs c (by simp))
      refine ⟨Step.axiom i c :: s,by simp [Step.result,hs], ?_,?_⟩
      · simpa [reductionCount,List.filter_cons,Step.isReduction] using hr
      · intro a hm
        rcases List.mem_cons.1 hm with rfl|hm
        · simp [verifyStep,hi,hc c (hcs c (by simp)), Step.result]
        · exact hv a hm
  obtain ⟨s,hs,hr,hv⟩ := h F.matrix (fun _ h => h)
  refine ⟨s,by simpa using congrArg List.length hs,hr,?_⟩
  simpa [hs] using verifySteps_fixed_base F [] [] s hv

lemma certify_prefix (F : Formula) (s : List Step) (p : List Clause)
    (hWF : wellFormed F = true) (hv : verifySteps F s [] = some p) (he : ([] : Clause) ∈ p) :
    ∃ pr : List Step, pr.IsPrefix s ∧ verify F pr = true := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.1 he
  refine ⟨s.take (i+1),⟨s.drop (i+1),List.take_append_drop _ _⟩,?_⟩
  simpa only [check_encode] using check_of_verified_empty_line F s p i hWF hv hi

lemma reduction_mono {s t : List Step} (h : s.IsPrefix t) : reductionCount s ≤ reductionCount t :=
  (h.sublist.filter _).length_le

lemma charge_le_plus (F : Formula) (s : List Step) : chargedLines F s ≤ F.matrix.length+s.length :=
  Nat.add_le_add_left (List.filter_sublist (p := Step.isInference) (l := s)).length_le _

lemma Circuit.decls_length {n g : Nat} (c : Circuit (Fin n) g) : c.decls.length = g := by
  induction c <;> simp_all [Circuit.decls]

lemma encode_matrix_size {n g : Nat} (c : Circuit (Fin n) g) (hn : 2 ≤ n) :
    (encode c (.nil : Circuit (Fin (n+g+n)) 0)).matrix.length ≤ 4*g+4*n :=
  by
    have h (ds : List GateDecl) : (ds.flatMap GateDecl.clauses).length ≤ 4*ds.length := by
      induction ds with
      | nil => simp
      | cons d ds ih =>
        have hd : d.clauses.length ≤ 4 := by
          rw [GateDecl.clauses_length]
          exact Nat.pow_le_pow_right (by decide) d.names_length
        simp only [List.flatMap_cons,List.length_append,List.length_cons]
        omega
    have hh := h c.decls
    rw [c.decls_length] at hh
    simp only [encode,Circuit.decls, List.flatMap_nil,List.length_append, List.length_nil,
      baseClauseCount n (n+g) (Nat.le_add_right _ _),outputClauses,List.length_cons]
    omega

def upper_prefix {n g : Nat} (c : Circuit (Fin n) g) (hn : 2 ≤ n) :
    GuardPrefix (encode c (.nil : Circuit (Fin (n+g+n)) 0)) (n+g) where
  zLevel := 1
  universal := by simp [quantifier?,encode,locate]
  level := by simp [level?,encode,locate]
  earlyEx := fun v hv => by simp [quantifier?,encode,locate,hv]
  earlyLevel := fun v hv => ⟨0,by simp [level?,encode,locate,hv],by decide⟩
  lateEx := fun v h₁ hv => by
    have hm : v < n+g+n := by
      rw [encode_vars _ _ hn] at hv
      simpa using hv
    simp [quantifier?,encode,locate,show ¬ v < n+g by omega,show v ≠ n+g by omega,
      h₁,show v < n+g+1+(n-1) by omega]

lemma matrix_base {n g : Nat} (c : Circuit (Fin n) g) (i : Nat) (hi : 0 < i) (hn : i < n)
    (s t : Bool) :
    canonicalize (xclause (inputParityName (n+g) i) i (inputParityName (n+g) (i+1)) s t) ∈
      (encode c (.nil : Circuit (Fin (n+g+n)) 0)).matrix := by
  have hne : inputParityName (n+g) i ≠ i := by simp [inputParityName]; split <;> omega
  have h := xorClause_mem _ _ (inputParityName (n+g) (i+1)) hne s t
  have hb : baseGate (n+g) (i-1) = xorGate (inputParityName (n+g) i) i
      (inputParityName (n+g) (i+1)) := by
    simp [baseGate,xorGate,inputParityName,show ¬ i+1 ≤ 1 by omega,show i-1+1=i by omega]
  have hd : baseGate (n+g) (i-1) ∈ baseDecls n (n+g) :=
    List.mem_map.2 ⟨i-1,List.mem_range.2 (by omega),rfl⟩
  have hmat := List.mem_flatMap.2 ⟨_,hd,hb.symm ▸ h⟩
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hmat))

lemma matrix_end {n g : Nat} (c : Circuit (Fin n) g) (hn : 2 ≤ n) (bit : Bool) :
    canonicalize [⟨n+g,bit⟩,⟨inputParityName (n+g) n,bit⟩] ∈
      (encode c (.nil : Circuit (Fin (n+g+n)) 0)).matrix := by
  have hp : n+g < inputParityName (n+g) n := by
    simp [inputParityName, show ¬ n ≤ 1 by omega]
    omega
  let c' : Clause := [⟨n+g,bit⟩,⟨inputParityName (n+g) n,bit⟩]
  have hcan : canonical c' = true := by simp [c',canonical,hp]
  have he : canonicalize c' = c' := by
    apply List.Subset.antisymm_of_pairwise (canonical_pairwise _ (canonicalize_canonical _))
      (canonical_pairwise _ hcan)
    · intro l hl
      exact (canonicalize_mem _ (fun v => canonical_no_both _ _ hcan) l).1 hl
    · intro l hl
      exact (canonicalize_mem _ (fun v => canonical_no_both _ _ hcan) l).2 hl
  change canonicalize c' ∈ _
  rw [he]
  apply List.mem_append_left
  apply List.mem_append_right
  cases bit <;> simp [c',outputClauses]

theorem balanced_upper (n k h : Nat) (hn : 2 ≤ n) :
    ∃ (c : Circuit (Fin n) (n-threshold n k h)) (s : List Step),
      c.depthBound h ∧ n-threshold n k h ≤ k ∧
      verify (encode c (.nil : Circuit (Fin (n+(n-threshold n k h)+n)) 0)) s = true ∧
      reductionCount s ≤ 2^threshold n k h ∧
      chargedLines (encode c (.nil : Circuit (Fin (n+(n-threshold n k h)+n)) 0)) s
        ≤ 36*n + 5*2^threshold n k h := by
  let m := threshold n k h
  let ts : Forest := blocks h m n
  have ⟨hl,hs,hg,hk,hd⟩ := balanced_budget n k h (by omega)
  change ts.length = m at hl
  change Forest.leaves ts = n at hs
  change Forest.gates ts = n-m at hg
  change Forest.gates ts ≤ k at hk
  rw [hg] at hk
  change ∀ t ∈ ts, t.depth ≤ h at hd
  have hnil : (Circuit.nil : Circuit (Fin n) 0).depthBound h := by
    intro w
    rcases w with i|v
    · exact Nat.zero_le _
    · exact Fin.elim0 v
  obtain ⟨c₀,hcd,hc⟩ := Forest.compile ts 0 h (.nil : Circuit (Fin n) 0)
    (by omega) hnil hd
  let eqg : 0+Forest.gates ts = n-m := by omega
  let c : Circuit (Fin n) (n-m) := eqg ▸ c₀
  have hcd' : c.decls = Forest.defs n ts 0 0 := by simpa [c,Circuit.cast_decls,Circuit.decls] using hcd
  let z := n+(n-m)
  let F := encode c (.nil : Circuit (Fin (z+n)) 0)
  have hwf := encode_wellFormed c (.nil : Circuit (Fin (z+n)) 0) hn
  let P : GuardPrefix F z := upper_prefix c hn
  obtain ⟨init,hinit,hrinit,hvi⟩ := init_exact F hwf
  have C : IntervalContext F F.matrix n z :=
    ⟨by omega,P.earlyEx,fun v hv hu => P.lateEx v hv (by
      rw [encode_vars c _ hn]; simpa using hu),
      fun i hi hj s t => matrix_base c i hi hj s t⟩
  have hgate (d) (hd : d ∈ Forest.defs n ts 0 0) (cl) (hcl : cl ∈ d.clauses) : cl ∈ F.matrix := by
    rw [← hcd'] at hd
    exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_flatMap.2 ⟨d,hd,hcl⟩)))
  have hup := (Forest.linkProof C ts 0 0 (by omega) (by omega) hgate).bind
    (fun q hp hq => Forest.finish (C.mono hp) P ts hn hs (by omega) hq
      (fun bit => hp.sublist.subset (matrix_end c hn bit)))
  obtain ⟨extra,he,hr,hve,hemp⟩ := hup
  have hverify : verifySteps F (init++extra) [] = some (F.matrix ++ extra.map Step.result) := by
    rw [verifySteps_append,hvi]
    exact hve
  have he' : ([] : Clause) ∈ F.matrix ++ extra.map Step.result := by
    simpa [Available,canonicalize,sortedVars] using hemp
  obtain ⟨s,hsub,hvs⟩ := certify_prefix F _ _ hwf hverify he'
  have hred := reduction_mono hsub
  simp only [reductionCount,List.filter_append,List.length_append] at hr hrinit hred
  have hmat := encode_matrix_size c hn
  have hlen := hsub.sublist.length_le
  simp only [List.length_append,hinit] at hlen
  refine ⟨c,s,(Circuit.cast_depthBound _ _ _).2 hc,hk,hvs,?_,?_⟩
  · change (s.filter Step.isReduction).length ≤ 2^m
    rw [← hl]
    omega
  · have hcharge := charge_le_plus F s
    change F.matrix.length ≤ 4*(n-m)+4*n at hmat
    change chargedLines F s ≤ 36*n + 5*2^m
    rw [hl,hg] at he
    omega

end QParity
