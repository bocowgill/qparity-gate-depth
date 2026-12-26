module

public import QParity.Circuit
public import QParity.Extraction

@[expose] public noncomputable section

namespace QParity

open ChessPerfectPlay.QResolution Finset

section Tests

variable {α : Type*} [Fintype α] [LinearOrder α]

def firesAt (e : Nat → Bool) (t : Test) : Bool := !t.retained.eval e

lemma listAnswer_first (e : Nat → Bool) (ts : List Test) :
    listAnswer e ts = (ts[ts.findIdx (firesAt e)]?).map Test.answer := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases h : t.retained.eval e <;>
      simp [listAnswer,List.findIdx_cons,firesAt,h,ih]

def order (e : Cube α → Nat → Bool) (ts : List Test)
    (target : Cube α → Bool) (correct : ∀ x, listAnswer (e x) ts = some (target x)) :
    OrderedTests α ts.length where
  test := fun j x => firesAt (e x) ts[j.val]
  winner := fun x => ⟨ts.findIdx (firesAt (e x)), by
    have h := correct x
    rw [listAnswer_first] at h
    by_contra! hn
    rw [List.getElem?_eq_none hn] at h
    cases h⟩
  fires := fun x => List.findIdx_getElem
  earliest := fun x j hj => by
    by_contra! hn
    have hh := List.not_of_lt_findIdx (p := firesAt (e x)) (xs := ts) hn
    exact Bool.false_ne_true (hh.symm.trans hj)

omit [Fintype α] [LinearOrder α] in
lemma order_answer (e : Cube α → Nat → Bool) (ts : List Test) (target : Cube α → Bool)
    (correct : ∀ x, listAnswer (e x) ts = some (target x)) (x : Cube α) :
    ts[(order e ts target correct).winner x].answer = target x := by
  have h := correct x
  rw [listAnswer_first] at h
  change Option.map Test.answer ts[((order e ts target correct).winner x).val]? = _ at h
  rw [List.getElem?_eq_getElem (order e ts target correct |>.winner x).isLt] at h
  exact Option.some.inj h

omit [Fintype α] [LinearOrder α] in
lemma order_different (e : Cube α → Nat → Bool) (ts : List Test) (target : Cube α → Bool)
    (correct : ∀ x, listAnswer (e x) ts = some (target x))
    (sensitive : ∀ x i, target x ≠ target (flip x i)) :
    ∀ x i, (order e ts target correct).winner x ≠ (order e ts target correct).winner (flip x i) := by
  intro x i h
  apply sensitive x i
  exact (order_answer e ts target correct x).symm.trans
    ((congrArg (fun j : Fin ts.length => ts[j.val].answer) h).trans
      (order_answer e ts target correct (flip x i)))

omit [Fintype α] [LinearOrder α] in
lemma local_failure_of_clause {e : Cube α → Nat → Bool} {w : Nat} (t : Test)
    (h : ∀ l ∈ t.retained, ∃ S : Finset α, S.card ≤ w ∧ DependsOn (fun x => e x l.var) S) :
    LocalFailure w (fun x => firesAt (e x) t) := by
  intro x hx
  have ht : t.retained.eval (e x) = true := Bool.eq_true_of_not_eq_false (by simpa [firesAt] using hx)
  obtain ⟨l,hl,he⟩ := List.any_eq_true.1 ht
  obtain ⟨S,hs,hd⟩ := h l hl
  refine ⟨S,hs,fun y hy => ?_⟩
  have hh := hd y x hy
  have hval : l.eval (e y) = true := by simpa only [Literal.eval, hh] using he
  have hc : t.retained.eval (e y) = true := List.any_eq_true.2 ⟨l,hl,hval⟩
  simp [firesAt,hc]

end Tests

/-- Semantic interface between a concrete PCNF encoding and the lower proof.
It demands all opponent-bit completions and covers *every* early coordinate
that can occur in a retained clause. -/
structure Projection {α : Type*} {g : Nat} (c : Circuit α g) (F : Formula) (z : Nat)
    (target : Cube α → Bool) where
  eval : Cube α → Nat → Bool
  unique : ∀ u, quantifier? F u = some .all → u = z
  coordinate : ∀ v, early F z v → ∃ w, ∀ x, eval x v = c.eval x w
  complete : ∀ x, ∃ a : Nat → Bool, a z = !target x ∧ F.matrixEval a = true ∧
    ∀ v, early F z v → a v = eval x v

section Lower

variable {α : Type*} [Fintype α] [LinearOrder α] {g : Nat}
variable {c : Circuit α g} {F : Formula} {z : Nat} {target : Cube α → Bool}

theorem Projection.depth_bound (P : Projection c F z target)
    (sensitive : ∀ x i, target x ≠ target (flip x i))
    (h : Nat) (hc : ∀ w, c.depth w ≤ h) (steps : List Step)
    (hv : verify F steps = true) :
    2 ^ Fintype.card α ≤ (reductionCount steps) ^ (2 * 2^h) := by
  let ts := extract steps
  have good (x) : listAnswer (P.eval x) ts = some (target x) :=
    extract_correct F z steps hv P.unique _ _ (P.complete x)
  rw [← extract_length]
  apply (order P.eval ts target good).exp_bound _ (order_different _ _ _ _ sensitive)
  intro j
  apply local_failure_of_clause
  intro l hl
  obtain ⟨w,hw⟩ := P.coordinate l.var
    (extract_early F z steps P.unique hv ts[j.val] (List.getElem_mem _) l hl)
  exact ⟨c.support w, (c.support_card w).trans (Nat.pow_le_pow_right (by decide) (hc w)),
    fun x y he => (hw x).trans ((c.depends w x y he).trans (hw y).symm)⟩

omit [Fintype α] in
lemma fill_onFace (S : Finset α) (base : Cube α) (x : Cube S) :
    OnFace S base (fill S base x) := fun i hi => by simp [fill,hi]

omit [Fintype α] in
lemma fill_flip (S : Finset α) (base : Cube α) (x : Cube S) (i : S) :
    fill S base (flip x i) = flip (fill S base x) i.val := by
  funext j
  by_cases hji : j = i.val
  · subst j
    simp [fill,i.prop]
  · rw [flip_other _ hji]
    by_cases hj : j ∈ S
    · simp [fill,hj,flip_other _ (fun h : (⟨j,hj⟩ : S)=i => hji (congrArg Subtype.val h))]
    · simp [fill,hj]

omit [Fintype α] in
lemma SmallOnFace.lift {S : Finset α} {base : Cube α} {f : Cube α → Bool}
    (hf : SmallOnFace S base f) : ∃ V : Finset S, V.card ≤ 1 ∧
      DependsOn (fun x => f (fill S base x)) V := by
  obtain ⟨T,hT,hc,hd⟩ := hf
  let emb : T ↪ S := ⟨fun i => ⟨i.val,hT i.prop⟩,
    fun _ _ e => Subtype.ext (congrArg (fun i : S => i.val) e)⟩
  let V := (univ : Finset T).map emb
  have hc' : V.card ≤ 1 := by simpa [V] using hc
  refine ⟨V,hc',fun x y h => ?_⟩
  apply hd (fill S base x) (fill S base y) (fill_onFace S base x) (fill_onFace S base y)
  intro i hi
  have hv : emb ⟨i,hi⟩ ∈ V := mem_map.2 ⟨⟨i,hi⟩,mem_univ _,rfl⟩
  have hh : x ⟨i,hT hi⟩ = y ⟨i,hT hi⟩ := h _ hv
  simpa only [fill,dite_eq_left (hT hi)] using hh

theorem Projection.gate_bound (P : Projection c F z target)
    (sensitive : ∀ x i, target x ≠ target (flip x i)) (steps : List Step)
    (hv : verify F steps = true) :
    2 ^ (Fintype.card α - g) ≤ (reductionCount steps)^2 := by
  obtain ⟨S,hs,hface⟩ := c.face (fun _ => false)
  let ts := extract steps
  let project := fill S (fun _ => false)
  let assign := P.eval ∘ project
  let f := target ∘ project
  have good (x) : listAnswer (assign x) ts = some (f x) :=
    extract_correct F z steps hv P.unique _ _ (P.complete (project x))
  have sens (x : Cube S) (i : S) : f x ≠ f (flip x i) := by
    simpa only [f,Function.comp_apply,project,fill_flip] using sensitive (project x) i.val
  have hloc (j) : LocalFailure 1 ((order assign ts f good).test j) := by
    apply local_failure_of_clause
    intro l hl
    obtain ⟨w,hw⟩ := P.coordinate l.var
      (extract_early F z steps P.unique hv ts[j.val] (List.getElem_mem _) l hl)
    simpa only [Function.comp_apply,assign,hw,project] using (hface w).lift
  have hh := (order assign ts f good).exp_bound hloc (order_different _ _ _ _ sens)
  rw [← extract_length]
  exact (Nat.pow_le_pow_right (by decide) (show Fintype.card α - g ≤ Fintype.card S by
    simp only [Fintype.card_coe]; omega)).trans hh

end Lower

end QParity
