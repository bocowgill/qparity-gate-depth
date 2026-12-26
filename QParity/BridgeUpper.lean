module

public import QParity.GuardUpper

@[expose] public section

namespace QParity

open ChessPerfectPlay.QResolution

set_option maxHeartbeats 1500000

/-- One interval bridge reduces the right-child pivot for each left bit,
then resolves on the left-child output. -/
theorem bridge_core (F : Formula) (p : List Clause) (g : Clause) (l r u b : Nat)
    (aBit outBit : Bool) (cost : Nat)
    (names : ([l,r,u,b] ++ g.map Literal.var).Nodup)
    (ql : quantifier? F l = some .ex) (qr : quantifier? F r = some .ex)
    (join : ∀ s (q : List Clause), p.IsPrefix q →
      Extend F q cost 0 (fun q' => Available q'
        (⟨l,!s⟩ :: ⟨r,!(xor s outBit)⟩ :: ⟨b,xor aBit outBit⟩ :: g)))
    (gates : ∀ s, Available p [⟨l,!s⟩,⟨r,xor s outBit⟩,⟨u,!outBit⟩]) :
    Extend F p (2*cost+3) 0 (fun p' => Available p'
      (⟨u,!outBit⟩ :: ⟨b,xor aBit outBit⟩ :: g)) := by
  have nn := names
  simp only [List.cons_append,List.nil_append,List.nodup_cons,List.mem_cons,not_or,
    List.mem_map,not_exists,not_and] at nn
  obtain ⟨⟨hlr,hlu,hlb,hlg⟩,⟨hru,hrb,hrg⟩,⟨hub,hug⟩,hbg,hg⟩ := nn
  have hlig (v : Literal) (hv : v ∈ g) : v.var ≠ l := hlg v hv
  have hrig (v : Literal) (hv : v ∈ g) : v.var ≠ r := hrg v hv
  have huig (v : Literal) (hv : v ∈ g) : v.var ≠ u := hug v hv
  have hbig (v : Literal) (hv : v ∈ g) : v.var ≠ b := hbg v hv
  have hrest := nodup_cons_lit b (xor aBit outBit) g hbig hg
  have huN := nodup_cons_lit u (!outBit) _ (fun v hv => by
    rcases List.mem_cons.1 hv with rfl|hv
    · exact Ne.symm hub
    · exact huig _ hv) hrest
  have branch (s : Bool) (q : List Clause) (hp : p.IsPrefix q) :
      Extend F q (cost+1) 0 (fun q' =>
        Available q' (⟨l,!s⟩::⟨u,!outBit⟩::⟨b,xor aBit outBit⟩::g)) := by
    refine (join s q hp).bind (r' := 0) (fun q' hqq hjoin => ?_)
    let d := xor s outBit
    have hg' := (gates s).mono (hp.trans hqq)
    apply resolve_mem F q' r (!d) _ _ _ qr hjoin hg'
    · apply noComplement_of_nodup
      simp only [List.map_cons, List.nodup_cons,List.mem_cons,not_or,
        List.mem_map,not_exists,not_and]
      exact ⟨⟨hlr,hlb,hlg⟩,⟨hrb,hrg⟩,hbg,hg⟩
    · apply noComplement_of_nodup
      simp [hlr,hlu,hru]
    · apply noComplement_of_nodup
      simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or,
        List.mem_map,not_exists,not_and]
      exact ⟨⟨hlu,hlb,hlg⟩,⟨hub,hug⟩,hbg,hg⟩
    · simp [d]
    · simp [d]
    · intro v
      have h1 (he : v = ⟨l,!s⟩) : v.var ≠ r := he ▸ hlr
      have h2 (he : v = ⟨r,!d⟩) : v.var = r := congrArg Literal.var he
      have h3 (he : v = ⟨r,d⟩) : v.var = r := congrArg Literal.var he
      have h4 (he : v = ⟨b,xor aBit outBit⟩) : v.var ≠ r := he ▸ Ne.symm hrb
      have h5 (he : v = ⟨u,!outBit⟩) : v.var ≠ r := he ▸ Ne.symm hru
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      dsimp only [d] at h2 h3
      tauto
  have h := (branch false p List.prefix_rfl).bind (fun q hp hf =>
    (branch true q hp).bind (fun q' hqq ht =>
      merge_guards F q' l _ ql (fun v hv => by
        rcases List.mem_cons.1 hv with rfl|hv
        · exact Ne.symm hlu
        · rcases List.mem_cons.1 hv with rfl|hv
          · exact Ne.symm hlb
          · exact hlig v hv) huN ht (hf.mono hqq)))
  exact h.append_goal (by omega) (by omega)

/-- Resolve the two child equations at their shared late endpoint.
The right-bit choice is the one consistent with the desired root bit. -/
theorem bridge_join (F : Formula) (p : List Clause) (g : Clause) (l r b c : Nat)
    (aBit outBit s : Bool)
    (names : ([c,l,r,b] ++ g.map Literal.var).Nodup)
    (qc : quantifier? F c = some .ex)
    (left : Available p (⟨c,xor aBit s⟩::⟨l,!s⟩::g))
    (right : Available p (xclause c r b (xor aBit s) (xor s outBit))) :
    Extend F p 1 0 (fun p' => Available p'
      (⟨l,!s⟩ :: ⟨r,!(xor s outBit)⟩ :: ⟨b,xor aBit outBit⟩ :: g)) := by
  have nn := names
  simp only [List.cons_append,List.nil_append,List.nodup_cons,List.mem_cons,not_or,
    List.mem_map,not_exists,not_and] at nn
  obtain ⟨⟨hcl,hcr,hcb,hcg⟩,⟨hlr,hlb,hlg⟩,⟨hrb,hrg⟩,hbg,hg⟩ := nn
  have xorCancel : xor (xor aBit s) (xor s outBit) = xor aBit outBit := by
    cases aBit <;> cases s <;> cases outBit <;> decide
  apply resolve_mem F p c (xor aBit s) _ _ _ qc left right
  · apply noComplement_of_nodup
    simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or,
      List.mem_map,not_exists,not_and]
    exact ⟨⟨hcl,hcg⟩,hlg,hg⟩
  · apply noComplement_of_nodup
    simp [xclause,hcr,hcb,hrb]
  · apply noComplement_of_nodup
    simp only [List.map_cons,List.nodup_cons,List.mem_cons,not_or,
      List.mem_map,not_exists,not_and]
    exact ⟨⟨hlr,hlb,hlg⟩,⟨hrb,hrg⟩,hbg,hg⟩
  · exact List.mem_cons_self
  · exact List.mem_cons_self
  · intro v
    have h1 (he : v = ⟨l,!s⟩) : v.var ≠ c := he ▸ Ne.symm hcl
    have h2 (he : v = ⟨r,!(xor s outBit)⟩) : v.var ≠ c := he ▸ Ne.symm hcr
    have h3 (he : v = ⟨b,xor aBit outBit⟩) : v.var ≠ c := he ▸ Ne.symm hcb
    have h4 (he : v = ⟨c,xor aBit s⟩) : v.var = c := congrArg Literal.var he
    have h5 (he : v = ⟨c,!(xor aBit s)⟩) : v.var = c := congrArg Literal.var he
    have h6 (he : v ∈ g) : v.var ≠ c := hcg _ he
    simp only [xclause,List.mem_cons,List.not_mem_nil,or_false,xorCancel]
    tauto

/-- The degenerate first leaf x_1 already is the shared endpoint. -/
theorem bridge_at_first_leaf (F : Formula) (p : List Clause) (l r u b : Nat) (outBit : Bool)
    (names : [l,r,u,b].Nodup) (ql : quantifier? F l = some .ex) (qr : quantifier? F r = some .ex)
    (right : ∀ s t, Available p (xclause l r b s t))
    (gates : ∀ s, Available p [⟨l,!s⟩,⟨r,xor s outBit⟩,⟨u,!outBit⟩]) :
    Extend F p 3 0 (fun p' => Available p' [⟨u,!outBit⟩,⟨b,outBit⟩]) := by
  simpa using bridge_core F p [] l r u b false outBit 0 (by simpa using names) ql qr
    (fun s q hq => Extend.pure (by
      have h := (right s (xor s outBit)).mono hq
      have hh : xor s (xor s outBit) = outBit := by cases s <;> cases outBit <;> decide
      simpa [xclause,hh] using h)) gates

end QParity
