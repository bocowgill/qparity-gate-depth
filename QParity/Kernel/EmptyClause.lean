module

public import QParity.Kernel.Encoding

@[expose] public section

namespace ChessPerfectPlay.QResolution.Continuation

/-- If the matrix already contains the empty clause, its single axiom line is
an accepted certificate. This applies with any well-formed prefix, including
an empty prefix and unused binders. -/
theorem check_axiom_empty (F : Formula) (hWF : wellFormed F = true)
    (i : Nat) (hi : F.matrix[i]? = some []) :
    check F (encode [.axiom i []]) = true := by
  rw [check_encode]
  simp [verify, verifySteps, verifyStep, hWF, hi, canonical, Step.result]

theorem complete_of_empty_matrix_clause (F : Formula)
    (hWF : wellFormed F = true) (hEmpty : ([] : Clause) ∈ F.matrix) :
    ∃ p : ByteArray, check F p = true := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hEmpty
  exact ⟨encode [.axiom i []], check_axiom_empty F hWF i hi⟩

/-- Full completeness on the zero-binder subdomain. A well-formed matrix
without binders can contain only empty clauses; falsity makes it nonempty. -/
theorem complete_empty_prefix (F : Formula) (hBlocks : F.blocks = [])
    (hWF : wellFormed F = true) (hFalse : ¬ Truth F) :
    ∃ p : ByteArray, check F p = true := by
  have hmat : F.matrix.all (fun c ↦ canonical c &&
      c.all (fun l ↦ l.var ∈ F.variables)) = true :=
    (Bool.and_eq_true_iff.mp hWF).2
  have hclauses : ∀ c ∈ F.matrix, c = [] := by
    intro c hc
    have hgood := (List.all_eq_true.mp hmat) c hc
    have hvars := (Bool.and_eq_true_iff.mp hgood).2
    cases c with
    | nil => rfl
    | cons l ls =>
        have hl := (List.all_eq_true.mp hvars) l (by simp)
        simp [Formula.variables, hBlocks] at hl
  have hnonempty : F.matrix ≠ [] := by
    intro hempty
    apply hFalse
    simp [Truth, Formula.binders, hBlocks, Formula.matrixEval, hempty,
      quantified]
  cases hm : F.matrix with
  | nil => exact False.elim (hnonempty hm)
  | cons c cs =>
      have hc : c = [] := hclauses c (by simp [hm])
      apply complete_of_empty_matrix_clause F hWF
      simp [hm, hc]

end ChessPerfectPlay.QResolution.Continuation
