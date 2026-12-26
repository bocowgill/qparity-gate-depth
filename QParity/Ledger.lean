module

public import QParity.ThresholdLower
public import QParity.Kernel.Truncation

@[expose] public section

namespace QParity

open ChessPerfectPlay.QResolution ChessPerfectPlay.QResolution.Continuation

/-- Proof fragments share their entire earlier trace. Budgets count only
new steps and reductions, so composing fragments preserves DAG sharing. -/
def Extend (F : Formula) (prior : List Clause) (ls rs : Nat) (goal : List Clause → Prop) : Prop :=
  ∃ more : List Step, more.length ≤ ls ∧ reductionCount more ≤ rs ∧
    verifySteps F more prior = some (prior ++ more.map Step.result) ∧
    goal (prior ++ more.map Step.result)

theorem Extend.pure {F : Formula} {prior : List Clause} {goal : List Clause → Prop}
    (h : goal prior) : Extend F prior 0 0 goal :=
  ⟨[],by simp,by simp [reductionCount],by simp [verifySteps],by simpa⟩

theorem Extend.weaken {F : Formula} {prior : List Clause} {ls rs ls' rs' : Nat}
    {goal goal' : List Clause → Prop} (e : Extend F prior ls rs goal)
    (hl : ls ≤ ls') (hr : rs ≤ rs') (hg : ∀ p, goal p → goal' p) :
    Extend F prior ls' rs' goal' := by
  obtain ⟨more,hm,hr',hv,h⟩ := e
  exact ⟨more,hm.trans hl,hr'.trans hr,hv,hg _ h⟩

theorem Extend.bind {F : Formula} {prior : List Clause} {l r l' r' : Nat}
    {goal goal' : List Clause → Prop} (e : Extend F prior l r goal)
    (next : ∀ p, prior.IsPrefix p → goal p → Extend F p l' r' goal') :
    Extend F prior (l+l') (r+r') goal' := by
  obtain ⟨s,hs,hr,hv,hg⟩ := e
  obtain ⟨t,ht,htr,hvt,hgt⟩ := next _ ⟨_,rfl⟩ hg
  refine ⟨s++t,by simpa using Nat.add_le_add hs ht,?_,?_,by simpa [List.append_assoc] using hgt⟩
  · simpa [reductionCount] using Nat.add_le_add hr htr
  · rw [verifySteps_append, hv]
    simpa [List.append_assoc] using hvt

theorem Extend.each {F : Formula} {α : Type} {p : List Clause} (xs : List α)
    (ls rs : Nat) (G : α → List Clause → Prop)
    (mono : ∀ x a b, a.IsPrefix b → G x a → G x b)
    (produce : ∀ x ∈ xs, ∀ q, p.IsPrefix q → Extend F q ls rs (G x)) :
    Extend F p (xs.length*ls) (xs.length*rs) (fun q => ∀ x ∈ xs, G x q) := by
  induction xs generalizing p with
  | nil => simpa using (Extend.pure (F := F) (prior := p) (goal := fun q => ∀ x ∈ ([] : List α), G x q) (by simp))
  | cons x xs ih =>
    have one := produce x (by simp) p (List.prefix_rfl)
    have h := one.bind (l' := xs.length*ls) (r' := xs.length*rs) (fun q hq hx =>
      (ih (p := q) (fun y hy b hb => produce y (List.mem_cons_of_mem _ hy) b (hq.trans hb))).bind
        (l' := 0) (r' := 0) (fun b hb hy => Extend.pure (goal := fun b => ∀ v ∈ x :: xs, G v b) (fun v hv => by
          rcases List.mem_cons.1 hv with rfl| hv
          · exact mono _ _ _ hb hx
          · exact hy _ hv)))
    simpa [List.length_cons, Nat.succ_mul, Nat.add_comm] using h

def Available (p : List Clause) (raw : Clause) : Prop := canonicalize raw ∈ p

def NoComplement (c : Clause) : Prop :=
  ∀ v, ¬ (hasLiteral c v true = true ∧ hasLiteral c v false = true)

lemma noComplement_of_nodup {c : Clause} (h : (c.map Literal.var).Nodup) : NoComplement c := by
  intro v hboth
  obtain ⟨hp,hn⟩ := hboth
  rw [hasLiteral_iff_mem] at hp hn
  have he := List.inj_on_of_nodup_map h hp hn rfl
  cases he

lemma canonicalize_mem (c : Clause) (hc : NoComplement c) (l : Literal) :
    l ∈ canonicalize c ↔ l ∈ c := by
  cases l with
  | mk v s => exact canonicalize_mem_iff c v s hc

lemma sameLiterals_of_mem (a b : Clause) (h : ∀ l, l ∈ a ↔ l ∈ b) :
    sameLiterals a b = true := by
  simp only [sameLiterals, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  exact ⟨fun l hl => (h l).1 hl,fun l hl => (h l).2 hl⟩

lemma canon_pair (v : Nat) (b : Bool) (c : Clause) (hc : NoComplement (⟨v,b⟩::c))
    (fresh : ∀ l ∈ c, l.var ≠ v) :
    hasLiteral (canonicalize (⟨v,b⟩::c)) v b = true ∧
      hasLiteral (canonicalize (⟨v,b⟩::c)) v (!b) = false ∧
      ∀ l, l ∈ otherLiterals (canonicalize (⟨v,b⟩::c)) v ↔ l ∈ c := by
  have hpos : hasLiteral (canonicalize (⟨v,b⟩::c)) v b = true :=
    (hasLiteral_iff_mem _ _ _).2 ((canonicalize_mem _ hc _).2 (by simp))
  refine ⟨hpos, ?_, fun l => ?_⟩
  · have hh := canonical_no_both (canonicalize (⟨v,b⟩::c)) v (canonicalize_canonical _)
    cases b
    · cases he : hasLiteral (canonicalize (⟨v,false⟩::c)) v true <;> simp_all
    · cases he : hasLiteral (canonicalize (⟨v,true⟩::c)) v false <;> simp_all
  · simp only [otherLiterals,List.mem_filter,canonicalize_mem _ hc,List.mem_cons,
      bne_iff_ne,ne_eq]
    constructor
    · rintro ⟨rfl|hl,hh⟩
      · contradiction
      · exact hl
    · intro hl
      exact ⟨Or.inr hl,fresh l hl⟩

lemma canonicalize_congr {a b : Clause} (h : ∀ l, l ∈ a ↔ l ∈ b) :
    canonicalize a = canonicalize b := by
  have hv : sortedVars a = sortedVars b := by
    exact List.Subset.antisymm_of_pairwise (sortedVars_pairwise a) (sortedVars_pairwise b)
      (fun v hv => by simpa only [mem_sortedVars,h] using hv)
      (fun v hv => by simpa only [mem_sortedVars,← h] using hv)
  unfold canonicalize
  rw [hv]
  congr 1
  funext v
  congr 1
  apply Bool.eq_iff_iff.2
  simpa [hasLiteral_iff_mem] using h ⟨v,true⟩

theorem resolve_canon (F : Formula) (p : List Clause) (v : Nat) (b : Bool) (a c out : Clause)
    (hv : quantifier? F v = some .ex)
    (ha : Available p (⟨v,b⟩::a)) (hc : Available p (⟨v,!b⟩::c))
    (hA : NoComplement (⟨v,b⟩::a)) (hC : NoComplement (⟨v,!b⟩::c))
    (fa : ∀ l ∈ a, l.var ≠ v) (fc : ∀ l ∈ c, l.var ≠ v)
    (hr : NoComplement out) (hm : ∀ l, l ∈ out ↔ l ∈ a ∨ l ∈ c) :
    Extend F p 1 0 (fun q => Available q out) := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.1 ha
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.1 hc
  obtain ⟨hpos,hneg,hRest⟩ := canon_pair v b a hA fa
  obtain ⟨hpos',hneg',hRest'⟩ := canon_pair v (!b) c hC fc
  let s := if b then Step.resolve i j v (canonicalize out)
    else Step.resolve j i v (canonicalize out)
  have hstep : verifyStep F p s = some (canonicalize out) := by
    cases b
    · simp only [Bool.not_false, Bool.not_true] at hpos' hneg' hneg hRest'
      have hh := sameLiterals_of_mem (canonicalize out)
        (otherLiterals (canonicalize (⟨v,true⟩::c)) v ++ otherLiterals (canonicalize (⟨v,false⟩::a)) v)
        (fun l => by rw [canonicalize_mem _ hr,List.mem_append,hRest',hRest,hm,or_comm])
      simp [s,verifyStep,hi,hj,resolutionRule,canonicalize_canonical,hv,hpos,hneg,hpos',hneg',hh]
    · simp only [Bool.not_false, Bool.not_true] at hpos' hneg' hneg hRest'
      have hh := sameLiterals_of_mem (canonicalize out)
        (otherLiterals (canonicalize (⟨v,true⟩::a)) v ++ otherLiterals (canonicalize (⟨v,false⟩::c)) v)
        (fun l => by rw [canonicalize_mem _ hr,List.mem_append,hRest,hRest',hm])
      simp [s,verifyStep,hi,hj,resolutionRule,canonicalize_canonical,hv,hpos,hneg,hpos',hneg',hh]
  have hs : s.result = canonicalize out := by cases b <;> rfl
  have hred : s.isReduction = false := by cases b <;> rfl
  exact ⟨[s],by simp,by simp [reductionCount,hred], by simp [verifySteps,hstep,hs],
    by simp [Available,hs]⟩

theorem Available.mono {p q : List Clause} (hp : p.IsPrefix q) {r : Clause} (h : Available p r) :
    Available q r := hp.sublist.subset h

theorem Available.reorder {p : List Clause} {a b : Clause} (h : Available p a)
    (he : ∀ l, l ∈ a ↔ l ∈ b) : Available p b := by
  unfold Available at *
  rwa [← canonicalize_congr he]

lemma NoComplement.congr {a b : Clause} (h : NoComplement a)
    (he : ∀ l, l ∈ a ↔ l ∈ b) : NoComplement b := by
  intro v
  simpa only [hasLiteral_iff_mem,he] using h v

theorem resolve_mem (F : Formula) (p : List Clause) (v : Nat) (b : Bool) (a c out : Clause)
    (hv : quantifier? F v = some .ex)
    (ha : Available p a) (hc : Available p c)
    (hA : NoComplement a) (hC : NoComplement c) (hr : NoComplement out)
    (hp : Literal.mk v b ∈ a) (hn : Literal.mk v (!b) ∈ c)
    (hm : ∀ l, l ∈ out ↔ (l.var ≠ v ∧ (l ∈ a ∨ l ∈ c))) :
    Extend F p 1 0 (fun q => Available q out) := by
  let tail (cs : Clause) := otherLiterals cs v
  have he (cs : Clause) (β : Bool) (hh : NoComplement cs) (hs : Literal.mk v β ∈ cs) :
      ∀ l, l ∈ cs ↔ l ∈ Literal.mk v β :: tail cs := by
    intro l
    simp only [tail,otherLiterals,List.mem_cons,List.mem_filter,bne_iff_ne]
    constructor
    · intro hl
      by_cases hvar : l.var = v
      · left
        rcases l with ⟨j,d⟩
        change j=v at hvar
        subst j
        cases d <;> cases β <;> simp_all only [Literal.mk.injEq]
        · exact (hh v ⟨(hasLiteral_iff_mem _ _ _).2 hs,(hasLiteral_iff_mem _ _ _).2 hl⟩).elim
        · exact (hh v ⟨(hasLiteral_iff_mem _ _ _).2 hl,(hasLiteral_iff_mem _ _ _).2 hs⟩).elim
      · exact Or.inr ⟨hl,hvar⟩
    · rintro (rfl|⟨h,_⟩)
      · exact hs
      · exact h
  apply resolve_canon F p v b (tail a) (tail c) out hv (ha.reorder (he a b hA hp))
    (hc.reorder (he c (!b) hC hn)) (hA.congr (he a b hA hp))
    (hC.congr (he c (!b) hC hn))
  · intro l hl
    simpa [tail,otherLiterals] using (List.mem_filter.1 hl).2
  · intro l hl
    simpa [tail,otherLiterals] using (List.mem_filter.1 hl).2
  · exact hr
  · intro l
    rw [hm]
    simp only [tail,otherLiterals,List.mem_filter,bne_iff_ne]
    tauto

theorem Extend.append_goal {F : Formula} {p : List Clause} {l r : Nat}
    {goal : List Clause → Prop} (h : Extend F p l r goal) {l' r' : Nat}
    (hl : l ≤ l') (hr : r ≤ r') : Extend F p l' r' goal :=
  h.weaken hl hr (fun _ h => h)

theorem reduce_canon (F : Formula) (p : List Clause) (v k : Nat) (b : Bool) (a : Clause)
    (hv : quantifier? F v = some .all) (hk : level? F v = some k)
    (ha : Available p (⟨v,b⟩::a)) (hn : NoComplement (⟨v,b⟩::a))
    (hf : ∀ l ∈ a, l.var ≠ v) (hA : NoComplement a)
    (hr : ∀ l ∈ a, ∃ j, level? F l.var = some j ∧ j ≤ k) :
    Extend F p 1 1 (fun q => Available q a) := by
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.1 ha
  obtain ⟨hp,hm,hRest⟩ := canon_pair v b a hn hf
  have hc := sameLiterals_of_mem (canonicalize a) _ (fun l => (canonicalize_mem _ hA l).trans (hRest l).symm)
  have hlevels :
      (canonicalize a).all (fun l => (level? F l.var).any (· ≤ k)) = true := by
    apply List.all_eq_true.2
    intro l hl
    obtain ⟨j,hj,hj'⟩ := hr l ((canonicalize_mem _ hA _).1 hl)
    simp [hj,hj']
  have hstep :
      reductionRule F (canonicalize (⟨v,b⟩::a)) v (canonicalize a) = true := by
    cases b <;> simp_all [reductionRule,canonicalize_canonical]
  let s := Step.reduce i v (canonicalize a)
  exact ⟨[s],by simp,by change 1 ≤ 1; omega,
    by simp [s,verifySteps,verifyStep,hi,hstep,Step.result],by simp [s,Available,Step.result]⟩

end QParity
