module

public import QParity.Ledger

@[expose] public section

namespace QParity

open ChessPerfectPlay.QResolution

abbrev Stage := Nat × Nat

def xclause (a x b : Nat) (s t : Bool) : Clause :=
  [⟨a,!s⟩,⟨x,!t⟩,⟨b,xor s t⟩]

def endpointGuard (a : Nat) (b : Bool) (g : Clause) : Clause := ⟨a,b⟩ :: g

def stepLinks (p : List Clause) : Nat → List Stage → Prop
  | _, [] => True
  | a, (x,b)::xs => (∀ s t, Available p (xclause a x b s t)) ∧ stepLinks p b xs

def increasingEnd : Nat → List Stage → Prop
  | _, [] => True
  | a, (_,b)::xs => a < b ∧ increasingEnd b xs

def endOf : Nat → List Stage → Nat
  | a, [] => a
  | _, (_,b)::xs => endOf b xs

lemma stepLinks_mono {p q : List Clause} (h : p.IsPrefix q) {a : Nat} {xs : List Stage}
    (hlinks : stepLinks p a xs) : stepLinks q a xs := by
  induction xs generalizing a with
  | nil => trivial
  | cons s xs ih => exact ⟨fun _ _ => (hlinks.1 _ _).mono h, ih hlinks.2⟩

lemma endpoint_order {a : Nat} {xs : List Stage} (h : increasingEnd a xs) : a ≤ endOf a xs := by
  induction xs generalizing a with
  | nil => exact le_refl _
  | cons s xs ih => exact h.1.le.trans (ih h.2)

lemma nodup_cons_lit (v : Nat) (b : Bool) (g : Clause)
    (hv : ∀ l ∈ g, l.var ≠ v) (h : (g.map Literal.var).Nodup) :
    ((Literal.mk v b :: g).map Literal.var).Nodup := by
  simp only [List.map_cons,List.nodup_cons,List.mem_map,not_exists,not_and]
  exact ⟨fun l hl e => hv l hl e,h⟩

def GuardReady (z : Nat) (xs : List Stage) (g : Clause) : Prop :=
  (g.map Literal.var ++ xs.map Prod.fst).Nodup ∧
    (∀ l ∈ g, l.var < z) ∧ (∀ p ∈ xs, p.1 < z)

lemma GuardReady.nodup {z : Nat} {xs : List Stage} {g : Clause}
    (h : GuardReady z xs g) : (g.map Literal.var).Nodup := (List.nodup_append.1 h.1).1

lemma GuardReady.fresh {z x b : Nat} {xs : List Stage} {g : Clause}
    (h : GuardReady z ((x,b)::xs) g) : ∀ l ∈ g, l.var ≠ x := by
  intro l hl he
  exact (List.nodup_append.1 h.1).2.2 _ (List.mem_map_of_mem hl) x (by simp) he

lemma GuardReady.next {z x b : Nat} {xs : List Stage} {g : Clause}
    (h : GuardReady z ((x,b)::xs) g) (s : Bool) : GuardReady z xs (⟨x,s⟩::g) := by
  have hx := h.2.2 (x,b) (by simp)
  refine ⟨?_,?_ ,fun p hp => h.2.2 p (by simp [hp])⟩
  · change (x :: g.map Literal.var ++ xs.map Prod.fst).Nodup
    have ⟨hg,hs,hd⟩ := List.nodup_append.1 h.1
    change (x::xs.map Prod.fst).Nodup at hs
    obtain ⟨hxs,hxs'⟩ := List.nodup_cons.1 hs
    refine List.nodup_cons.2 ⟨?_,List.nodup_append.2 ⟨hg,hxs',fun i hi j hj => hd i hi j (by simp [hj])⟩⟩
    intro hm
    rcases List.mem_append.1 hm with hm | hm
    · exact hd x hm x (by simp) rfl
    · exact hxs hm
  · intro l hl
    rcases List.mem_cons.1 hl with rfl | hl
    · exact hx
    · exact h.2.1 l hl

/-- Quantifier and level facts used by the guard compiler. -/
structure GuardPrefix (F : Formula) (z : Nat) where
  zLevel : Nat
  universal : quantifier? F z = some .all
  level : level? F z = some zLevel
  earlyEx : ∀ v < z, quantifier? F v = some .ex
  earlyLevel : ∀ v < z, ∃ j, level? F v = some j ∧ j ≤ zLevel
  lateEx : ∀ v, z < v → v ∈ F.variables → quantifier? F v = some .ex

lemma append_guard (F : Formula) (p : List Clause) (z a x b : Nat)
    (current bit : Bool) (g : Clause) (ha : z < a) (hb : a < b) (hx : x < z)
    (hd : (g.map Literal.var).Nodup) (hf : ∀ l ∈ g, l.var ≠ x)
    (he : ∀ l ∈ g, l.var < z) (qa : quantifier? F a = some .ex)
    (first : Available p (endpointGuard a current g))
    (second : Available p (xclause a x b current bit)) :
    Extend F p 1 0 (fun q => Available q (endpointGuard b (xor current bit) (⟨x,!bit⟩::g))) := by
  have nv : ∀ l ∈ g, l.var ≠ a := fun l hl e => by have := he l hl; omega
  have nb : ∀ l ∈ g, l.var ≠ b := fun l hl e => by have := he l hl; omega
  apply resolve_mem F p a current _ _ _ qa first second
  · exact noComplement_of_nodup (nodup_cons_lit _ _ _ nv hd)
  · apply noComplement_of_nodup
    simp [xclause,show a ≠ x by omega,show a ≠ b by omega, show x ≠ b by omega]
  · apply noComplement_of_nodup
    apply nodup_cons_lit _ _ _ _ (nodup_cons_lit _ _ _ hf hd)
    intro l hl hn
    rcases List.mem_cons.1 hl with rfl | hl
    · change x=b at hn; omega
    · exact nb l hl hn
  · exact List.mem_cons_self
  · exact List.mem_cons_self
  · intro l
    have h₁ (e : l = ⟨x,!bit⟩) : l.var ≠ a := by rw [e]; exact Nat.ne_of_lt (hx.trans ha)
    have h₂ (e : l = ⟨b,xor current bit⟩) : l.var ≠ a := by rw [e]; exact Nat.ne_of_gt hb
    have h₃ (e : l = ⟨a,current⟩) : l.var = a := congrArg Literal.var e
    have h₄ (e : l = ⟨a,!current⟩) : l.var = a := congrArg Literal.var e
    simp only [endpointGuard,xclause,List.mem_cons,List.not_mem_nil,or_false]
    tauto

lemma end_guard {z : Nat} (F : Formula) (P : GuardPrefix F z) (p : List Clause) (a : Nat)
    (current : Bool) (g : Clause) (ha : z < a) (qa : quantifier? F a = some .ex)
    (hd : (g.map Literal.var).Nodup) (he : ∀ l ∈ g, l.var < z)
    (first : Available p (endpointGuard a current g))
    (last : Available p [⟨z,!current⟩,⟨a,!current⟩]) :
    Extend F p 2 1 (fun q => Available q g) := by
  have nv : ∀ l ∈ g, l.var ≠ a := fun l hl e => by have := he l hl; omega
  have nz : ∀ l ∈ g, l.var ≠ z := fun l hl => Nat.ne_of_lt (he l hl)
  have hz := noComplement_of_nodup (nodup_cons_lit z (!current) g nz hd)
  have h₁ : Extend F p 1 0 (fun q => Available q (⟨z,!current⟩::g)) := by
    apply resolve_mem F p a current _ _ _ qa first last
    · exact noComplement_of_nodup (nodup_cons_lit _ _ _ nv hd)
    · apply noComplement_of_nodup
      simp [Nat.ne_of_lt ha]
    · exact hz
    · exact List.mem_cons_self
    · simp
    · intro l
      have h₁ (e : l = ⟨z,!current⟩) : l.var ≠ a := by rw [e]; exact Nat.ne_of_lt ha
      have h₃ (e : l = ⟨a,current⟩) : l.var = a := congrArg Literal.var e
      have h₄ (e : l = ⟨a,!current⟩) : l.var = a := congrArg Literal.var e
      simp only [endpointGuard,List.mem_cons,List.not_mem_nil,or_false]
      tauto
  exact h₁.bind (fun q _ hq => reduce_canon F q z P.zLevel (!current) g P.universal P.level
    hq hz nz (noComplement_of_nodup hd) (fun l hl => P.earlyLevel _ (he l hl)))

lemma merge_guards (F : Formula) (p : List Clause) (x : Nat) (g : Clause)
    (qx : quantifier? F x = some .ex) (hf : ∀ l ∈ g, l.var ≠ x)
    (hd : (g.map Literal.var).Nodup)
    (h₀ : Available p (⟨x,false⟩::g)) (h₁ : Available p (⟨x,true⟩::g)) :
    Extend F p 1 0 (fun q => Available q g) :=
  resolve_canon F p x false g g g qx h₀ h₁
    (noComplement_of_nodup (nodup_cons_lit _ _ _ hf hd))
    (noComplement_of_nodup (nodup_cons_lit _ _ _ hf hd))
    hf hf (noComplement_of_nodup hd) (fun _ => by simp)

def guardCost : Nat → Nat
  | 0 => 2
  | n+1 => 2*guardCost n+3

theorem guardCost_exact (n : Nat) : guardCost n + 3 = 5*2^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [guardCost,pow_succ]; omega

/-- General shared guard compiler. Once the local endpoint links are present,
the number of eliminations depends only on the remaining block count. -/
theorem guardProof (F : Formula) (z : Nat) (P : GuardPrefix F z) (p : List Clause)
    (xs : List Stage) (a : Nat) (g : Clause) (current : Bool)
    (ha : z < a) (qa : quantifier? F a = some .ex)
    (ex : ∀ st ∈ xs, quantifier? F st.2 = some .ex)
    (inc : increasingEnd a xs) (safe : GuardReady z xs g)
    (start : Available p (endpointGuard a current g))
    (links : stepLinks p a xs)
    (ends : ∀ b, Available p [⟨z,b⟩,⟨endOf a xs,b⟩]) :
    Extend F p (guardCost xs.length) (2^xs.length) (fun q => Available q g) := by
  induction xs generalizing p a g current with
  | nil =>
    exact end_guard F P p a current g ha qa safe.nodup safe.2.1 start (ends (!current))
  | cons st xs ih =>
    obtain ⟨x,b⟩ := st
    have hx := safe.2.2 (x,b) (by simp)
    have hab : a < b := inc.1
    have qb := ex (x,b) (by simp)
    have qx := P.earlyEx x hx
    have hf := safe.fresh
    have one (bit : Bool) (q : List Clause) (hp : p.IsPrefix q) :
        Extend F q (1 + guardCost xs.length) (2^xs.length)
          (fun r => Available r (⟨x,!bit⟩::g)) := by
      simpa only [Nat.zero_add] using (append_guard F q z a x b current bit g ha hab hx safe.nodup hf safe.2.1 qa
        (start.mono hp) ((links.1 _ _).mono hp)).bind
        (fun r hqr hr => ih r b _ _ (ha.trans hab) qb
          (fun st hm => ex st (List.mem_cons_of_mem _ hm)) inc.2 (safe.next (!bit)) hr
          (stepLinks_mono (hp.trans hqr) links.2) (fun bit => (ends bit).mono (hp.trans hqr)))
    have h := (one false p List.prefix_rfl).bind (fun q hp h₁ =>
      (one true q hp).bind (fun r hq h₀ => merge_guards F r x g qx hf safe.nodup h₀ (h₁.mono hq)))
    convert h using 1
    · simp only [List.length_cons,guardCost]; omega
    · simp only [List.length_cons,pow_succ]; omega

end QParity
