module

public import QParity.Syntax

@[expose] public section

namespace ChessPerfectPlay.QResolution

abbrev Binder := Quantifier × Nat

def vars (bs : List Binder) : List Nat := bs.map Prod.snd

noncomputable def choose (P : Prop) : Bool := by
  classical
  exact if P then false else true

/-- A proof-side canonical play of the quantified game.  Existential choices
use recursive truth; the executable certificate checker does not call this. -/
noncomputable def play (bs : List Binder) (M : (Nat → Bool) → Bool)
    (a α : Nat → Bool) : Nat → Bool :=
  match bs with
  | [] => a
  | (Quantifier.all, v) :: rest =>
      play rest M (Function.update a v (α v)) α
  | (Quantifier.ex, v) :: rest =>
      let b := choose (quantified rest M (Function.update a v false))
      play rest M (Function.update a v b) α

theorem play_wins (bs : List Binder) (M : (Nat → Bool) → Bool)
    (a α : Nat → Bool) (h : quantified bs M a) : M (play bs M a α) = true := by
  induction bs generalizing a with
  | nil => simpa [play, quantified] using h
  | cons q rest ih =>
      cases q with
      | mk quant v =>
          cases quant with
          | all =>
              by_cases hv : α v = false
              · simpa [play, quantified, hv] using ih (Function.update a v false) h.1
              · have ht : α v = true := by cases hα : α v <;> simp_all
                simpa [play, quantified, ht] using ih (Function.update a v true) h.2
          | ex =>
              by_cases hf : quantified rest M (Function.update a v false)
              · simpa [play, choose, hf] using ih (Function.update a v false) hf
              · have ht : quantified rest M (Function.update a v true) :=
                  (show quantified rest M (Function.update a v false) ∨
                    quantified rest M (Function.update a v true) from h).resolve_left hf
                simpa [play, choose, hf] using ih (Function.update a v true) ht

theorem play_preserves (bs : List Binder) (M : (Nat → Bool) → Bool)
    (a α : Nat → Bool) (x : Nat) (hx : x ∉ vars bs) :
    play bs M a α x = a x := by
  induction bs generalizing a with
  | nil => rfl
  | cons q rest ih =>
      cases q with
      | mk quant v =>
          have hs : x ≠ v ∧ x ∉ vars rest := by simpa [vars] using hx
          have hne := hs.1
          have hrest := hs.2
          cases quant with
          | all =>
              simp only [play]
              rw [ih (Function.update a v (α v)) hrest]
              simp [hne]
          | ex =>
              simp only [play]
              rw [ih (Function.update a v
                (choose (quantified rest M (Function.update a v false)))) hrest]
              simp [hne]

theorem play_at_head (q : Quantifier) (v : Nat) (rest : List Binder)
    (M : (Nat → Bool) → Bool) (a α : Nat → Bool) (hv : v ∉ vars rest) :
    play ((q, v) :: rest) M a α v =
      match q with
      | .all => α v
      | .ex => choose (quantified rest M (Function.update a v false)) := by
  cases q with
  | all =>
      simp only [play]
      rw [play_preserves rest M (Function.update a v (α v)) α v hv]
      simp
  | ex =>
      simp only [play]
      rw [play_preserves rest M (Function.update a v
        (choose (quantified rest M (Function.update a v false)))) α v hv]
      simp

/-- Altering universal input after a binder leaves that binder's chosen value
unchanged.  The prefix before the binder is replayed from identical states. -/
theorem play_prefix_input_agree (pre post : List Binder) (q : Quantifier) (v : Nat)
    (M : (Nat → Bool) → Bool) (a α β : Nat → Bool)
    (hpost : v ∉ vars post)
    (hag : ∀ x ∈ vars (pre ++ [(q, v)]), α x = β x) :
    play (pre ++ (q, v) :: post) M a α v =
      play (pre ++ (q, v) :: post) M a β v := by
  induction pre generalizing a with
  | nil =>
      simp only [List.nil_append] at hag ⊢
      rw [play_at_head q v post M a α hpost,
        play_at_head q v post M a β hpost]
      cases q with
      | all => exact hag v (by simp [vars])
      | ex => rfl
  | cons b pre ih =>
      cases b with
      | mk quant w =>
          have htail : ∀ x ∈ vars (pre ++ [(q, v)]), α x = β x := by
            intro x hx
            apply hag x
            change x ∈ w :: vars (pre ++ [(q, v)])
            exact List.mem_cons_of_mem _ hx
          cases quant with
          | all =>
              have hw : α w = β w := hag w (by
                change w ∈ w :: vars (pre ++ [(q, v)])
                exact List.mem_cons_self)
              simpa [play, hw] using
                ih (Function.update a w (β w)) htail
          | ex =>
              simpa [play] using
                ih (Function.update a w
                  (choose (quantified (pre ++ (q, v) :: post) M
                    (Function.update a w false)))) htail

theorem vars_binders (F : Formula) : vars F.binders = F.variables := by
  simp [vars, Formula.binders, Formula.variables, Block.binders, List.map_flatMap]

theorem binders_nodup_of_wellFormed (F : Formula) (h : wellFormed F = true) :
    (vars F.binders).Nodup := by
  have hn : F.variables.Nodup := by
    simp only [wellFormed, Bool.and_eq_true] at h
    exact of_decide_eq_true h.1.2
  simpa [vars_binders] using hn

/-- An existential at a level no later than a universal is encountered first.
Different quantifiers cannot share a block. -/
theorem locate_order (bs : List Block) (e u le lu : Nat)
    (he : locate bs e = some (le, .ex))
    (hu : locate bs u = some (lu, .all)) (hle : le ≤ lu) :
    ∃ pre post : List Binder,
      bs.flatMap Block.binders = pre ++ (.ex, e) :: post ∧
      u ∉ vars (pre ++ [(.ex, e)]) := by
  induction bs generalizing le lu with
  | nil => simp [locate] at he
  | cons b tail ih =>
      by_cases heHead : e ∈ b.vars
      · by_cases huHead : u ∈ b.vars
        · simp [locate, heHead] at he
          simp [locate, huHead] at hu
          simp_all
        · simp [locate, heHead] at he
          obtain ⟨s, t, hs⟩ := List.mem_iff_append.mp heHead
          refine ⟨s.map (fun x ↦ (.ex, x)),
            t.map (fun x ↦ (.ex, x)) ++ tail.flatMap Block.binders, ?_, ?_⟩
          · simp [Block.binders, hs, he.2, List.map_append, List.append_assoc]
          · intro hmem
            have hcases : u ∈ s ∨ u = e := by simpa [vars] using hmem
            cases hcases with
            | inl hs0 => exact huHead (by simp [hs, hs0])
            | inr he0 => exact huHead (by simp [hs, he0])
      · by_cases huHead : u ∈ b.vars
        · cases htail : locate tail e with
          | none => simp [locate, heHead, htail] at he
          | some p =>
              cases p with
              | mk k q =>
                  simp [locate, heHead, htail] at he
                  simp [locate, huHead] at hu
                  omega
        · cases htailE : locate tail e with
          | none => simp [locate, heHead, htailE] at he
          | some p =>
              cases p with
              | mk k qe =>
                  cases htailU : locate tail u with
                  | none => simp [locate, huHead, htailU] at hu
                  | some p =>
                      cases p with
                      | mk j qu =>
                          simp [locate, heHead, htailE] at he
                          simp [locate, huHead, htailU] at hu
                          rcases he with ⟨hleq, hqe⟩
                          rcases hu with ⟨hluq, hqu⟩
                          subst qe
                          subst qu
                          obtain ⟨pre, post, hsplit, hnot⟩ :=
                            ih k j htailE htailU (by omega)
                          refine ⟨b.binders ++ pre, post, ?_, ?_⟩
                          · simp [hsplit, List.append_assoc]
                          · intro hmem
                            have hcases : u ∈ vars b.binders ∨
                                u ∈ vars (pre ++ [(.ex, e)]) := by
                              simpa [vars, List.map_append] using hmem
                            cases hcases with
                            | inl hb =>
                                apply huHead
                                simpa [vars, Block.binders] using hb
                            | inr hp => exact hnot hp

theorem locate_split (bs : List Block) (v k : Nat) (q : Quantifier)
    (h : locate bs v = some (k, q)) :
    ∃ pre post : List Binder,
      bs.flatMap Block.binders = pre ++ (q, v) :: post := by
  induction bs generalizing k with
  | nil => simp [locate] at h
  | cons b tail ih =>
      by_cases hv : v ∈ b.vars
      · simp [locate, hv] at h
        obtain ⟨s, t, hs⟩ := List.mem_iff_append.mp hv
        refine ⟨s.map (fun x ↦ (q, x)),
          t.map (fun x ↦ (q, x)) ++ tail.flatMap Block.binders, ?_⟩
        simp [Block.binders, hs, h.2, List.map_append, List.append_assoc]
      · cases htail : locate tail v with
        | none => simp [locate, hv, htail] at h
        | some p =>
            cases p with
            | mk j qt =>
                simp [locate, hv, htail] at h
                rcases h with ⟨_, hq⟩
                subst qt
                obtain ⟨pre, post, hs⟩ := ih j htail
                exact ⟨b.binders ++ pre, post, by simp [hs, List.append_assoc]⟩

theorem play_universal_at (pre post : List Binder) (u : Nat)
    (M : (Nat → Bool) → Bool) (a α : Nat → Bool)
    (hpost : u ∉ vars post) :
    play (pre ++ (.all, u) :: post) M a α u = α u := by
  induction pre generalizing a with
  | nil => simpa using play_at_head .all u post M a α hpost
  | cons b pre ih =>
      cases b with
      | mk q v =>
          cases q with
          | all => simpa [play] using ih (Function.update a v (α v))
          | ex =>
              simpa [play] using ih (Function.update a v
                (choose (quantified (pre ++ (.all, u) :: post) M
                  (Function.update a v false))))

theorem play_universal (F : Formula) (u k : Nat)
    (hWF : wellFormed F = true)
    (hu : locate F.blocks u = some (k, .all))
    (α : Nat → Bool) :
    play F.binders F.matrixEval (fun _ ↦ false) α u = α u := by
  obtain ⟨pre, post, hs⟩ := locate_split F.blocks u k .all hu
  have hn := binders_nodup_of_wellFormed F hWF
  rw [Formula.binders, hs] at hn ⊢
  have hpost : u ∉ vars post := by
    have hn' : (vars ((.all, u) :: post)).Nodup := by
      apply List.Nodup.of_append_right (l₁ := vars pre)
      simpa [vars, List.map_append] using hn
    exact (List.nodup_cons.mp hn').1
  exact play_universal_at pre post u F.matrixEval (fun _ ↦ false) α hpost

theorem play_existential_causal (F : Formula) (e u le lu : Nat)
    (hWF : wellFormed F = true)
    (he : locate F.blocks e = some (le, .ex))
    (hu : locate F.blocks u = some (lu, .all))
    (hle : le ≤ lu) (α : Nat → Bool) (b : Bool) :
    play F.binders F.matrixEval (fun _ ↦ false) α e =
      play F.binders F.matrixEval (fun _ ↦ false) (Function.update α u b) e := by
  obtain ⟨pre, post, hs, huNot⟩ := locate_order F.blocks e u le lu he hu hle
  have hn := binders_nodup_of_wellFormed F hWF
  rw [Formula.binders, hs] at hn ⊢
  have hpost : e ∉ vars post := by
    have hn' : (vars ((.ex, e) :: post)).Nodup := by
      apply List.Nodup.of_append_right (l₁ := vars pre)
      simpa [vars, List.map_append] using hn
    exact (List.nodup_cons.mp hn').1
  apply play_prefix_input_agree pre post .ex e F.matrixEval
    (fun _ ↦ false) α (Function.update α u b) hpost
  intro x hx
  have hxu : x ≠ u := by
    intro heq
    subst x
    exact huNot hx
  simp [hxu]

theorem play_retained (F : Formula) (e u le lu : Nat)
    (hWF : wellFormed F = true)
    (he : level? F e = some le)
    (hu : locate F.blocks u = some (lu, .all))
    (hle : le ≤ lu) (hne : e ≠ u)
    (α : Nat → Bool) (b : Bool) :
    play F.binders F.matrixEval (fun _ ↦ false) α e =
      play F.binders F.matrixEval (fun _ ↦ false) (Function.update α u b) e := by
  cases hloc : locate F.blocks e with
  | none => simp [level?, hloc] at he
  | some p =>
      cases p with
      | mk k q =>
          simp [level?, hloc] at he
          subst k
          cases q with
          | all =>
              rw [play_universal F e le hWF hloc,
                play_universal F e le hWF hloc]
              simp [hne]
          | ex =>
              exact play_existential_causal F e u le lu hWF hloc hu hle α b

end ChessPerfectPlay.QResolution
