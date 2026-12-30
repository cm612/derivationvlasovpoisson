module
public import RieszChaos.ProofsB.SoftUniform.T1aFrame
public import RieszChaos.ProofsB.SoftUniform.T1aBounds
public import RieszChaos.ProofsB.SoftVisitBounds
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false
/-!
# Short-time trajectory Taylor estimates for regularised kernel frames
-/
@[expose] public section
open MeasureTheory Set Filter Topology
open scoped Topology InnerProduct InnerProductSpace ENNReal NNReal
namespace RieszChaos.ProofsB.SoftUniform
open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
lemma sun_trajectory_diff_hasDeriv
    {K : Pos → Pos} {T0 : ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : sun_KernelSoftVlasovFrameOn K T0 g Φ) {r r' : ℝ}
    (hr : r ∈ softTimeInterval T0) (hr' : r' ∈ softTimeInterval T0)
    (_hrr' : r ≤ r') (x v₁ v₂ : Pos) :
    (∀ t ∈ Ico 0 (r' - r),
      HasDerivWithinAt (fun t' : ℝ =>
        position (Φ (r + t') r (x, v₁)) - position (Φ (r + t') r (x, v₂)))
        (velocity (Φ (r + t) r (x, v₁)) - velocity (Φ (r + t) r (x, v₂))) (Ici t) t) ∧
    (∀ t ∈ Ico 0 (r' - r),
      HasDerivWithinAt (fun t' : ℝ =>
        velocity (Φ (r + t') r (x, v₁)) - velocity (Φ (r + t') r (x, v₂)))
        (kernelRieszField K g (r + t) (position (Φ (r + t) r (x, v₁))) -
        kernelRieszField K g (r + t) (position (Φ (r + t) r (x, v₂)))) (Ici t) t) := by
  have hcoord : ∀ (t : ℝ) (ht : t ∈ Ico 0 (r' - r)) (z : Phase),
      HasDerivWithinAt (fun t' : ℝ => Φ (r + t') r z)
        (kernelVlasovField K g (r + t) (Φ (r + t) r z)) (Ici t) t := by
    intro t ht z
    have ht0 : 0 ≤ t := ht.1
    have htlt : t < r' - r := ht.2
    have hτmem : r + t ∈ softTimeInterval T0 :=
      ⟨by linarith [hr.1, ht0], by linarith [hr'.2, htlt]⟩
    have hτlt : r + t < T0 := by linarith [hr'.2, htlt]
    have hbase := sun_hasDerivWithinAt_Ici_of_soft (T0 := T0) (by linarith [hr.1, ht0]) hτlt
      (hframe.deriv (r + t) hτmem r hr z)
    have hlin : HasDerivWithinAt (fun t' : ℝ => r + t') 1 (Ici t) t := by
      simpa using ((hasDerivAt_id t).const_add r).hasDerivWithinAt
    have hmaps : MapsTo (fun t' : ℝ => r + t') (Ici t) (Ici (r + t)) := by
      intro t' ht'
      have ht'le : t ≤ t' := ht'
      exact show r + t ≤ r + t' by linarith
    have hcomp := hbase.scomp t hlin hmaps
    convert hcomp using 1
    · funext t'; rfl
    · simp [kernelVlasovField, velocity]
  constructor
  · intro t ht
    have h1 := hcoord t ht (x, v₁)
    have h2 := hcoord t ht (x, v₂)
    have hpos1 := (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivWithinAt t h1
    have hpos2 := (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivWithinAt t h2
    have hpos := hpos1.sub hpos2
    convert hpos using 1
    · funext t'; simp [position]
    · simp [kernelVlasovField, velocity]
  · intro t ht
    have h1 := hcoord t ht (x, v₁)
    have h2 := hcoord t ht (x, v₂)
    have hvel1 := (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivWithinAt t h1
    have hvel2 := (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivWithinAt t h2
    have hvel := hvel1.sub hvel2
    convert hvel using 1
    · funext t'; simp [velocity]
    · simp [kernelVlasovField, position, velocity]
lemma sun_trajectory_continuousOn
    {K : Pos → Pos} {T0 : ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : sun_KernelSoftVlasovFrameOn K T0 g Φ) {r r' : ℝ}
    (hr : r ∈ softTimeInterval T0) (hr' : r' ∈ softTimeInterval T0)
    (_hrr' : r ≤ r') (z : Phase) :
    ContinuousOn (fun t : ℝ => Φ (r + t) r z) (Icc 0 (r' - r)) := by
  have h0 : (0 : ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, by linarith [hr.1, hr.2]⟩
  have hprod : ContinuousOn (fun t : ℝ => Φ (r + t) 0 (Φ 0 r z))
      (Icc 0 (r' - r)) := by
    have h1 : ContinuousOn (fun p : ℝ × Phase => Φ p.1 0 p.2)
        (softTimeInterval T0 ×ˢ (univ : Set Phase)) :=
      hframe.contDiffOn.continuousOn
    have h2 : ContinuousOn (fun t : ℝ => ((r + t, Φ 0 r z) : ℝ × Phase))
        (Icc 0 (r' - r)) := by
      refine (continuousOn_const.add continuousOn_id).prodMk continuousOn_const
    refine h1.comp h2 ?_
    intro t ht
    refine ⟨?_, mem_univ _⟩
    refine ⟨?_, ?_⟩
    · linarith [hr.1, ht.1]
    · have htle : t ≤ r' - r := ht.2
      linarith [hr'.2]
  refine hprod.congr ?_
  intro t ht
  have hmem : r + t ∈ softTimeInterval T0 := by
    refine ⟨?_, ?_⟩
    · linarith [hr.1, ht.1]
    · have htle : t ≤ r' - r := ht.2
      linarith [hr'.2]
  exact (hframe.composition (r + t) hmem 0 h0 r hr z).symm
lemma sun_trajectory_diff_continuousOn
    {K : Pos → Pos} {T0 : ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : sun_KernelSoftVlasovFrameOn K T0 g Φ) {r r' : ℝ}
    (hr : r ∈ softTimeInterval T0) (hr' : r' ∈ softTimeInterval T0)
    (hrr' : r ≤ r') (z₁ z₂ : Phase) :
    ContinuousOn (fun t : ℝ => Φ (r + t) r z₁) (Icc 0 (r' - r)) ∧
    ContinuousOn (fun t : ℝ => Φ (r + t) r z₂) (Icc 0 (r' - r)) :=
  ⟨sun_trajectory_continuousOn hframe hr hr' hrr' z₁,
   sun_trajectory_continuousOn hframe hr hr' hrr' z₂⟩
/-- Short-time velocity Taylor estimate for two Vlasov trajectories starting at
the same position `x` and different velocities. -/
theorem sun_trajectory_position_taylor_forward_aux
    {K : Pos → Pos} {T0 : ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : sun_KernelSoftVlasovFrameOn K T0 g Φ) (L : ℝ) (hL0 : 0 ≤ L)
    (hL : ∀ t ∈ softTimeInterval T0, ∀ x₁ x₂ : Pos,
      ‖kernelRieszField K g t x₁ - kernelRieszField K g t x₂‖ ≤ L * ‖x₁ - x₂‖)
    {r r' : ℝ} (hr : r ∈ softTimeInterval T0) (hr' : r' ∈ softTimeInterval T0)
    (hrr' : r ≤ r') (x v₁ v₂ : Pos) (hLs : L * (r' - r) ^ 2 ≤ 1) :
    ‖position (Φ r' r (x, v₁)) - position (Φ r' r (x, v₂)) -
        (r' - r) • (v₁ - v₂)‖ ≤
      (L / 2) * (r' - r) ^ 3 * ‖v₁ - v₂‖ := by
  set s : ℝ := r' - r with hsdef
  have hs0 : 0 ≤ s := sub_nonneg.mpr hrr'
  set a : ℝ → Pos := fun t =>
    position (Φ (r + t) r (x, v₁)) - position (Φ (r + t) r (x, v₂)) with ha
  set b : ℝ → Pos := fun t =>
    velocity (Φ (r + t) r (x, v₁)) - velocity (Φ (r + t) r (x, v₂)) with hb
  set b' : ℝ → Pos := fun t =>
    kernelRieszField K g (r + t) (position (Φ (r + t) r (x, v₁))) -
      kernelRieszField K g (r + t) (position (Φ (r + t) r (x, v₂))) with hb'
  have hcont1 := (sun_trajectory_diff_continuousOn hframe hr hr' hrr' (x, v₁) (x, v₂)).1
  have hcont2 := (sun_trajectory_diff_continuousOn hframe hr hr' hrr' (x, v₁) (x, v₂)).2
  have ha_cont : ContinuousOn a (Icc 0 s) :=
    (continuous_fst.comp_continuousOn hcont1).sub (continuous_fst.comp_continuousOn hcont2)
  have hb_cont : ContinuousOn b (Icc 0 s) :=
    (continuous_snd.comp_continuousOn hcont1).sub (continuous_snd.comp_continuousOn hcont2)
  have hder := sun_trajectory_diff_hasDeriv (hframe := hframe) hr hr' hrr' x v₁ v₂
  have ha_deriv : ∀ t ∈ Ico 0 s, HasDerivWithinAt a (b t) (Ici t) t := by
    intro t ht
    have h := hder.1 t (by simpa [hsdef] using ht)
    simpa [ha, hb, position, velocity] using h
  have hb_deriv : ∀ t ∈ Ico 0 s, HasDerivWithinAt b (b' t) (Ici t) t := by
    intro t ht
    have h := hder.2 t (by simpa [hsdef] using ht)
    simpa [hb, hb', position, velocity] using h
  have hb'_bound : ∀ t ∈ Ico 0 s, ‖b' t‖ ≤ L * ‖a t‖ := by
    intro t ht
    have hmem : r + t ∈ softTimeInterval T0 := by
      refine ⟨?_, ?_⟩
      · linarith [hr.1, hs0, ht.1]
      · have htlt : t < s := ht.2
        have h1 : r + t < r' := by linarith
        exact le_of_lt (lt_of_lt_of_le h1 hr'.2)
    have h := hL (r + t) hmem
      (position (Φ (r + t) r (x, v₁))) (position (Φ (r + t) r (x, v₂)))
    simpa [a, b'] using h
  have ha0 : a 0 = 0 := by
    simp [ha, position, hframe.identity r hr]
  have hmain := svb_second_order_approx_right (E := Pos) (s := s) (L := L) hs0 hL0
    ha_cont hb_cont ha_deriv hb_deriv hb'_bound ha0 hLs
  have hmem_s : s ∈ Icc 0 s := ⟨hs0, le_rfl⟩
  have h := hmain s hmem_s
  have hb0 : b 0 = v₁ - v₂ := by
    simp [b, hframe.identity r hr, velocity]
  have hsval : r + s = r' := by simp [hsdef]
  have ha_s : a s = position (Φ r' r (x, v₁)) - position (Φ r' r (x, v₂)) := by
    simp [a, hsval]
  rw [← ha_s, ← hb0]
  exact h
/-- Left derivative at an interior/boundary profile time. -/
lemma sun_trajectory_diff_hasDeriv_neg
    {K : Pos → Pos} {T0 : ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : sun_KernelSoftVlasovFrameOn K T0 g Φ) {r r' : ℝ}
    (hr : r ∈ softTimeInterval T0) (hr' : r' ∈ softTimeInterval T0)
    (_hrr' : r' ≤ r) (x v₁ v₂ : Pos) :
    (∀ t ∈ Ico 0 (r - r'),
      HasDerivWithinAt (fun t' : ℝ =>
        position (Φ (r - t') r (x, v₁)) - position (Φ (r - t') r (x, v₂)))
        (-(velocity (Φ (r - t) r (x, v₁)) - velocity (Φ (r - t) r (x, v₂)))) (Ici t) t) ∧
    (∀ t ∈ Ico 0 (r - r'),
      HasDerivWithinAt (fun t' : ℝ =>
        velocity (Φ (r - t') r (x, v₁)) - velocity (Φ (r - t') r (x, v₂)))
        (-(kernelRieszField K g (r - t) (position (Φ (r - t) r (x, v₁))) -
        kernelRieszField K g (r - t) (position (Φ (r - t) r (x, v₂))))) (Ici t) t) := by
  have hcoord : ∀ (t : ℝ) (ht : t ∈ Ico 0 (r - r')) (z : Phase),
      HasDerivWithinAt (fun t' : ℝ => Φ (r - t') r z)
        (- kernelVlasovField K g (r - t) (Φ (r - t) r z)) (Ici t) t := by
    intro t ht z
    have ht0 : 0 ≤ t := ht.1
    have htlt : t < r - r' := ht.2
    have hτmem : r - t ∈ softTimeInterval T0 :=
      ⟨by linarith [hr'.1, htlt], by linarith [hr.2]⟩
    have hτpos : 0 < r - t := by linarith [hr'.1, htlt]
    have hτle : r - t ≤ T0 := by linarith [hr.2]
    have hleft := sun_hasDerivWithinAt_Iic_of_soft (T0 := T0) hτpos hτle
      (hframe.deriv (r - t) hτmem r hr z)
    have hlin : HasDerivWithinAt (fun t' : ℝ => r - t') (-1) (Ici t) t := by
      have h := (hasDerivAt_id t).const_sub r
      simpa using h.hasDerivWithinAt
    have hmaps : MapsTo (fun t' : ℝ => r - t') (Ici t) (Iic (r - t)) := by
      intro t' ht'
      have ht'le : t ≤ t' := ht'
      exact show r - t' ≤ r - t by linarith
    have hcomp := hleft.scomp t hlin hmaps
    convert hcomp using 1
    · funext t'; rfl
    · simp
  constructor
  · intro t ht
    have h1 := hcoord t ht (x, v₁)
    have h2 := hcoord t ht (x, v₂)
    have hpos1 := (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivWithinAt t h1
    have hpos2 := (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivWithinAt t h2
    have hpos := hpos1.sub hpos2
    convert hpos using 1
    · funext t'; simp [position]
    · simp [kernelVlasovField, position, velocity]
      abel
  · intro t ht
    have h1 := hcoord t ht (x, v₁)
    have h2 := hcoord t ht (x, v₂)
    have hvel1 := (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivWithinAt t h1
    have hvel2 := (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivWithinAt t h2
    have hvel := hvel1.sub hvel2
    convert hvel using 1
    · funext t'; simp [velocity]
    · simp [kernelVlasovField, position, velocity]
      abel
lemma sun_trajectory_continuousOn_neg
    {K : Pos → Pos} {T0 : ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : sun_KernelSoftVlasovFrameOn K T0 g Φ) {r r' : ℝ}
    (hr : r ∈ softTimeInterval T0) (hr' : r' ∈ softTimeInterval T0)
    (_hrr' : r' ≤ r) (z : Phase) :
    ContinuousOn (fun t : ℝ => Φ (r - t) r z) (Icc 0 (r - r')) := by
  have h0 : (0 : ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, by linarith [hr.1, hr.2]⟩
  have hprod : ContinuousOn (fun t : ℝ => Φ (r - t) 0 (Φ 0 r z))
      (Icc 0 (r - r')) := by
    have h1 : ContinuousOn (fun p : ℝ × Phase => Φ p.1 0 p.2)
        (softTimeInterval T0 ×ˢ (univ : Set Phase)) :=
      hframe.contDiffOn.continuousOn
    have h2 : ContinuousOn (fun t : ℝ => ((r - t, Φ 0 r z) : ℝ × Phase))
        (Icc 0 (r - r')) := by
      refine (continuousOn_const.sub continuousOn_id).prodMk continuousOn_const
    refine h1.comp h2 ?_
    intro t ht
    have htle : t ≤ r - r' := ht.2
    have ht0 : 0 ≤ t := ht.1
    refine ⟨⟨?_, ?_⟩, mem_univ _⟩
    · linarith [hr'.1, htle]
    · linarith [hr.2, ht0]
  refine hprod.congr ?_
  intro t ht
  have htle : t ≤ r - r' := ht.2
  have ht0 : 0 ≤ t := ht.1
  have hmem : r - t ∈ softTimeInterval T0 :=
    ⟨by linarith [hr'.1, htle], by linarith [hr.2, ht0]⟩
  exact (hframe.composition (r - t) hmem 0 h0 r hr z).symm
theorem sun_trajectory_position_taylor_backward_aux
    {K : Pos → Pos} {T0 : ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : sun_KernelSoftVlasovFrameOn K T0 g Φ) (L : ℝ) (hL0 : 0 ≤ L)
    (hL : ∀ t ∈ softTimeInterval T0, ∀ x₁ x₂ : Pos,
      ‖kernelRieszField K g t x₁ - kernelRieszField K g t x₂‖ ≤ L * ‖x₁ - x₂‖)
    {r r' : ℝ} (hr : r ∈ softTimeInterval T0) (hr' : r' ∈ softTimeInterval T0)
    (hrr' : r' ≤ r) (x v₁ v₂ : Pos) (hLs : L * (r - r') ^ 2 ≤ 1) :
    ‖position (Φ r' r (x, v₁)) - position (Φ r' r (x, v₂)) -
        (r' - r) • (v₁ - v₂)‖ ≤
      (L / 2) * (r - r') ^ 3 * ‖v₁ - v₂‖ := by
  set s : ℝ := r - r' with hsdef
  have hs0 : 0 ≤ s := sub_nonneg.mpr hrr'
  set a : ℝ → Pos := fun t =>
    position (Φ (r - t) r (x, v₁)) - position (Φ (r - t) r (x, v₂)) with ha
  set b : ℝ → Pos := fun t =>
    -(velocity (Φ (r - t) r (x, v₁)) - velocity (Φ (r - t) r (x, v₂))) with hb
  set b' : ℝ → Pos := fun t =>
    kernelRieszField K g (r - t) (position (Φ (r - t) r (x, v₁))) -
      kernelRieszField K g (r - t) (position (Φ (r - t) r (x, v₂))) with hb'
  have hcont1 := sun_trajectory_continuousOn_neg hframe hr hr' hrr' (x, v₁)
  have hcont2 := sun_trajectory_continuousOn_neg hframe hr hr' hrr' (x, v₂)
  have ha_cont : ContinuousOn a (Icc 0 s) :=
    (continuous_fst.comp_continuousOn hcont1).sub (continuous_fst.comp_continuousOn hcont2)
  have hb_cont : ContinuousOn b (Icc 0 s) :=
    ((continuous_snd.comp_continuousOn hcont1).sub
      (continuous_snd.comp_continuousOn hcont2)).neg
  have hder := sun_trajectory_diff_hasDeriv_neg (hframe := hframe) hr hr' hrr' x v₁ v₂
  have ha_deriv : ∀ t ∈ Ico 0 s, HasDerivWithinAt a (b t) (Ici t) t := by
    intro t ht
    have h := hder.1 t (by simpa [hsdef] using ht)
    convert h using 1
  have hb_deriv : ∀ t ∈ Ico 0 s, HasDerivWithinAt b (b' t) (Ici t) t := by
    intro t ht
    have h := hder.2 t (by simpa [hsdef] using ht)
    have hneg := h.neg
    convert hneg using 1
    simp [hb', position]
  have hb'_bound : ∀ t ∈ Ico 0 s, ‖b' t‖ ≤ L * ‖a t‖ := by
    intro t ht
    have hmem : r - t ∈ softTimeInterval T0 := by
      refine ⟨?_, ?_⟩
      · have htlt : t < s := ht.2
        linarith [hr'.1, htlt]
      · have ht0 : 0 ≤ t := ht.1
        linarith [hr.2, ht0]
    have h := hL (r - t) hmem
      (position (Φ (r - t) r (x, v₁))) (position (Φ (r - t) r (x, v₂)))
    simpa [a, b'] using h
  have ha0 : a 0 = 0 := by
    simp [ha, position, hframe.identity r hr]
  have hmain := svb_second_order_approx_right (E := Pos) (s := s) (L := L) hs0 hL0
    ha_cont hb_cont ha_deriv hb_deriv hb'_bound ha0 hLs
  have hmem_s : s ∈ Icc 0 s := ⟨hs0, le_rfl⟩
  have h := hmain s hmem_s
  have hb0 : b 0 = -(v₁ - v₂) := by
    simp [b, velocity, hframe.identity r hr]
  have hsval : r - s = r' := by simp [hsdef]
  have ha_s : a s = position (Φ r' r (x, v₁)) - position (Φ r' r (x, v₂)) := by
    simp [a, hsval]
  rw [← ha_s]
  have hgoal : a s - (r' - r) • (v₁ - v₂) = a s - s • b 0 := by
    have hsr : r' - r = -s := by simp [hsdef]
    rw [hsr, neg_smul, hb0, smul_neg, sub_neg_eq_add]
  rw [hgoal]
  have hb0norm : ‖b 0‖ = ‖v₁ - v₂‖ := by rw [hb0, norm_neg]
  rw [← hb0norm]
  exact h
/-- **Short-time trajectory position Taylor estimate for a regularised
kernel frame.**  With spatial field Lipschitz constant `L`, for
`L * |r' - r|^2 ≤ 1`,
`position (Φ r' r (x,v₁)) - position (Φ r' r (x,v₂)) - (r'-r)(v₁-v₂)`
is bounded by `(L/2) |r'-r|^3 |v₁-v₂|`. -/
theorem sun_trajectory_position_taylor
    {K : Pos → Pos} {T0 : ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : sun_KernelSoftVlasovFrameOn K T0 g Φ)
    (L : ℝ) (hL0 : 0 ≤ L)
    (hL : ∀ t ∈ softTimeInterval T0, ∀ x₁ x₂ : Pos,
      ‖kernelRieszField K g t x₁ - kernelRieszField K g t x₂‖ ≤ L * ‖x₁ - x₂‖) :
    ∀ r ∈ softTimeInterval T0, ∀ r' ∈ softTimeInterval T0,
      L * |r' - r| ^ 2 ≤ 1 →
      ∀ x v₁ v₂ : Pos,
        ‖position (Φ r' r (x, v₁)) - position (Φ r' r (x, v₂)) -
            (r' - r) • (v₁ - v₂)‖ ≤
          (L / 2) * |r' - r| ^ 3 * ‖v₁ - v₂‖ := by
  intro r hr r' hr' hLr x v₁ v₂
  rcases le_total r r' with hrr | hrr
  · have habs : |r' - r| = r' - r := abs_of_nonneg (sub_nonneg.mpr hrr)
    have h := sun_trajectory_position_taylor_forward_aux hframe L hL0 hL hr hr' hrr x v₁ v₂
      (by simpa [habs] using hLr)
    simpa [habs] using h
  · have habs : |r' - r| = r - r' := by
      rw [abs_of_nonpos (sub_nonpos.mpr hrr)]
      ring
    have h := sun_trajectory_position_taylor_backward_aux hframe L hL0 hL hr hr' hrr x v₁ v₂
      (by simpa [habs] using hLr)
    simpa [habs] using h
/-- Uniform Taylor bound for the regularised frame family, with `L` given
by `B.field_lipschitz` from `SoftBounds`. -/
theorem sun_regularised_trajectory_position_taylor
    {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds}
    {f : ℝ → Phase → ℝ} {fd : ℕ → ℝ → Phase → ℝ}
    (h : SoftSetup σ T0 χ B f fd) (N : ℕ)
    {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : sun_KernelSoftVlasovFrameOn
      (regularisedKernel 2 χ (softCutoffScale σ N)) T0 (fd N) Φ) :
    ∀ r ∈ softTimeInterval T0, ∀ r' ∈ softTimeInterval T0,
      B.field_lipschitz * |r' - r| ^ 2 ≤ 1 →
      ∀ x v₁ v₂ : Pos,
        ‖position (Φ r' r (x, v₁)) - position (Φ r' r (x, v₂)) -
            (r' - r) • (v₁ - v₂)‖ ≤
          (B.field_lipschitz / 2) * |r' - r| ^ 3 * ‖v₁ - v₂‖ := by
  have hL := (sun_regularisedField_uniform_bounds h N).2.1
  exact sun_trajectory_position_taylor hΦ B.field_lipschitz B.field_lipschitz_nonneg hL
/-- **Bundled uniform T1a bounds for the regularised frame family.**  For a
`SoftSetup` and any frame `Φ` of the regularised profile `fd N` at scale
`d_N`, all forward/backward flow Lipschitz and derivative bounds are
controlled by `exp (max 1 (2 B.field_lipschitz) T0)`, and the
characteristic Taylor remainder by `B.field_lipschitz`; the field
derivative is bounded by `D(χ) d_N^{-3}` with `D` independent of `N`. -/
theorem sun_regularised_flow_bounds {σ T0 : ℝ} {χ : ℝ → ℝ}
    {B : SoftBounds} {f : ℝ → Phase → ℝ} {fd : ℕ → ℝ → Phase → ℝ}
    (h : SoftSetup σ T0 χ B f fd) (N : ℕ)
    {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : sun_KernelSoftVlasovFrameOn
      (regularisedKernel 2 χ (softCutoffScale σ N)) T0 (fd N) Φ) :
    (∀ t ∈ softTimeInterval T0, ∀ z z' : Phase,
      dist (Φ t 0 z) (Φ t 0 z') ≤
        Real.exp (max 1 (2 * B.field_lipschitz) * T0) * dist z z') ∧
    (∀ t ∈ softTimeInterval T0, ∀ z : Phase,
      ‖fderiv ℝ (fun w : Phase => Φ t 0 w) z‖ ≤
        Real.exp (max 1 (2 * B.field_lipschitz) * T0)) ∧
    (∀ t ∈ softTimeInterval T0, ∀ z z' : Phase,
      dist (Φ 0 t z) (Φ 0 t z') ≤
        Real.exp (max 1 (2 * B.field_lipschitz) * T0) * dist z z') ∧
    (∀ t ∈ softTimeInterval T0, ∀ z : Phase,
      ‖fderiv ℝ (fun w : Phase => Φ 0 t w) z‖ ≤
        Real.exp (max 1 (2 * B.field_lipschitz) * T0)) ∧
    (∀ r ∈ softTimeInterval T0, ∀ r' ∈ softTimeInterval T0,
      B.field_lipschitz * |r' - r| ^ 2 ≤ 1 →
      ∀ x v₁ v₂ : Pos,
        ‖position (Φ r' r (x, v₁)) - position (Φ r' r (x, v₂)) -
            (r' - r) • (v₁ - v₂)‖ ≤
          (B.field_lipschitz / 2) * |r' - r| ^ 3 * ‖v₁ - v₂‖) :=
  ⟨sun_regularised_flow_dist_le h N hΦ,
    sun_regularised_flow_fderiv_bound h N hΦ,
    sun_regularised_backward_flow_dist_le h N hΦ,
    sun_regularised_backward_flow_fderiv_bound h N hΦ,
    sun_regularised_trajectory_position_taylor h N hΦ⟩
/-- **SoftUniform T1a main statement.**  Under a `SoftSetup`, every `N`
admits a regularised kernel frame, and all uniform flow bounds hold for
every such frame, with constants depending only on `B`, `T0` and `χ`
(the derivative constant `D` being independent of `N`). -/
theorem sun_T1a_regularisedFrame_uniform {σ T0 : ℝ} {χ : ℝ → ℝ}
    {B : SoftBounds} {f : ℝ → Phase → ℝ} {fd : ℕ → ℝ → Phase → ℝ}
    (h : SoftSetup σ T0 χ B f fd) :
    (∀ N : ℕ, ∃ Φ : ℝ → ℝ → Phase → Phase,
      sun_KernelSoftVlasovFrameOn
        (regularisedKernel 2 χ (softCutoffScale σ N)) T0 (fd N) Φ) ∧
    (∃ D : ℝ, 0 ≤ D ∧ ∀ N : ℕ, ∀ t ∈ softTimeInterval T0, ∀ x : Pos,
      ‖rkFieldDeriv 2 χ (softCutoffScale σ N) (fd N) t x‖ ≤
        D / (softCutoffScale σ N) ^ 3) ∧
    (∀ N : ℕ, ∀ Φ : ℝ → ℝ → Phase → Phase,
      sun_KernelSoftVlasovFrameOn
        (regularisedKernel 2 χ (softCutoffScale σ N)) T0 (fd N) Φ →
      (∀ t ∈ softTimeInterval T0, ∀ z z' : Phase,
        dist (Φ t 0 z) (Φ t 0 z') ≤
          Real.exp (max 1 (2 * B.field_lipschitz) * T0) * dist z z') ∧
      (∀ t ∈ softTimeInterval T0, ∀ z : Phase,
        ‖fderiv ℝ (fun w : Phase => Φ t 0 w) z‖ ≤
          Real.exp (max 1 (2 * B.field_lipschitz) * T0)) ∧
      (∀ t ∈ softTimeInterval T0, ∀ z z' : Phase,
        dist (Φ 0 t z) (Φ 0 t z') ≤
          Real.exp (max 1 (2 * B.field_lipschitz) * T0) * dist z z') ∧
      (∀ t ∈ softTimeInterval T0, ∀ z : Phase,
        ‖fderiv ℝ (fun w : Phase => Φ 0 t w) z‖ ≤
          Real.exp (max 1 (2 * B.field_lipschitz) * T0)) ∧
      (∀ r ∈ softTimeInterval T0, ∀ r' ∈ softTimeInterval T0,
        B.field_lipschitz * |r' - r| ^ 2 ≤ 1 →
        ∀ x v₁ v₂ : Pos,
          ‖position (Φ r' r (x, v₁)) - position (Φ r' r (x, v₂)) -
              (r' - r) • (v₁ - v₂)‖ ≤
            (B.field_lipschitz / 2) * |r' - r| ^ 3 * ‖v₁ - v₂‖)) :=
  ⟨sun_exists_regularisedFrame h,
    (by
      obtain ⟨D, hD0, hD⟩ := sun_regularised_field_derivative_bound_of_chi h.cutoff
      exact ⟨D, hD0, fun N => hD h N⟩),
    fun N Φ hΦ => sun_regularised_flow_bounds h N hΦ⟩
end RieszChaos.ProofsB.SoftUniform
