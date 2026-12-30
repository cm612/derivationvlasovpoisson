module

public import RieszChaos.ProofsB.SoftReverse.SdtVisit1

/-! # Continuity and measurability of the envelopes `E_a(X_u)` (prefix `sdt_`)

For `d > 0`, `E_a = sdyE a d` is continuous and `0 ≤ E_a ≤ d^{-a}` for `a ≥ 0`.  On `[0,T]` the map
`(u,z,z') ↦ E_a(X_u(z,z'))` is jointly continuous (the frame is `C¹` in the phase variable and time). -/

@[expose] public section

open MeasureTheory Set Metric
open scoped ENNReal
open RieszChaos RieszChaos.ProofsB.SoftUniform

namespace RieszChaos.ProofsB

/-- `E_a(x) = (max |x| d)^{-a}` is continuous in `x` when `d > 0`. -/
lemma sdt_sdyE_continuous (a : ℝ) {d : ℝ} (hd : 0 < d) : Continuous (fun x : Pos => sdyE a d x) := by
  unfold sdyE
  exact (continuous_norm.max continuous_const).rpow_const
    (fun x => Or.inl (lt_max_of_lt_right hd).ne')

/-- `0 ≤ E_a ≤ d^{-a}` for `a ≥ 0` and `d > 0`. -/
lemma sdt_sdyE_le (a : ℝ) (ha : 0 ≤ a) {d : ℝ} (hd : 0 < d) (x : Pos) :
    0 ≤ sdyE a d x ∧ sdyE a d x ≤ d ^ (-a) := by
  unfold sdyE
  refine ⟨Real.rpow_nonneg (le_of_lt (lt_max_of_lt_right hd)) _, ?_⟩
  exact Real.rpow_le_rpow_of_nonpos hd (le_max_right _ _) (neg_nonpos.mpr ha)

/-- The relative position is jointly continuous in `(u, z, z')` on `[0,T] × Phase × Phase`. -/
lemma sdt_sdyX_continuousOn {T : ℝ} {g : ℝ → Phase → ℝ} {K : Pos → Pos} {Φ : ℝ → ℝ → Phase → Phase}
    (hfr : sun_KernelSoftVlasovFrameOn K T g Φ) :
    ContinuousOn (fun p : ℝ × Phase × Phase => sdyX Φ p.1 p.2.1 p.2.2)
      ((softTimeInterval T) ×ˢ ((Set.univ : Set Phase) ×ˢ (Set.univ : Set Phase))) := by
  have hF : ContinuousOn (fun q : ℝ × Phase => Φ q.1 0 q.2) (softTimeInterval T ×ˢ (Set.univ : Set Phase)) :=
    hfr.contDiffOn.continuousOn
  have hmap : ∀ p ∈ (softTimeInterval T) ×ˢ ((Set.univ : Set Phase) ×ˢ (Set.univ : Set Phase)),
      ((p.1, p.2.1) : ℝ × Phase) ∈ softTimeInterval T ×ˢ (Set.univ : Set Phase) :=
    fun p hp => ⟨hp.1, Set.mem_univ _⟩
  have hmap' : ∀ p ∈ (softTimeInterval T) ×ˢ ((Set.univ : Set Phase) ×ˢ (Set.univ : Set Phase)),
      ((p.1, p.2.2) : ℝ × Phase) ∈ softTimeInterval T ×ˢ (Set.univ : Set Phase) :=
    fun p hp => ⟨hp.1, Set.mem_univ _⟩
  have h1 : ContinuousOn (fun p : ℝ × Phase × Phase => Φ p.1 0 p.2.1)
      ((softTimeInterval T) ×ˢ ((Set.univ : Set Phase) ×ˢ (Set.univ : Set Phase))) := by
    have hc : ContinuousOn (fun p : ℝ × Phase × Phase => ((p.1, p.2.1) : ℝ × Phase))
        ((softTimeInterval T) ×ˢ ((Set.univ : Set Phase) ×ˢ (Set.univ : Set Phase))) := by
      fun_prop
    exact hF.comp hc hmap
  have h2 : ContinuousOn (fun p : ℝ × Phase × Phase => Φ p.1 0 p.2.2)
      ((softTimeInterval T) ×ˢ ((Set.univ : Set Phase) ×ˢ (Set.univ : Set Phase))) := by
    have hc : ContinuousOn (fun p : ℝ × Phase × Phase => ((p.1, p.2.2) : ℝ × Phase))
        ((softTimeInterval T) ×ˢ ((Set.univ : Set Phase) ×ˢ (Set.univ : Set Phase))) := by
      fun_prop
    exact hF.comp hc hmap'
  unfold sdyX position
  exact (continuous_fst.continuousOn.comp h1 (fun p _ => Set.mem_univ _)).sub
    (continuous_fst.continuousOn.comp h2 (fun p _ => Set.mem_univ _))

/-- Joint continuity of `(u,z,z') ↦ E_a(X_u(z,z'))` on `[0,T] × Phase × Phase`. -/
lemma sdt_sdyE_joint_continuousOn {T : ℝ} {g : ℝ → Phase → ℝ} {K : Pos → Pos}
    {Φ : ℝ → ℝ → Phase → Phase} (hfr : sun_KernelSoftVlasovFrameOn K T g Φ)
    (a : ℝ) {d : ℝ} (hd : 0 < d) :
    ContinuousOn (fun p : ℝ × Phase × Phase => sdyE a d (sdyX Φ p.1 p.2.1 p.2.2))
      ((softTimeInterval T) ×ˢ ((Set.univ : Set Phase) ×ˢ (Set.univ : Set Phase))) :=
  (sdt_sdyE_continuous a hd).comp_continuousOn (sdt_sdyX_continuousOn hfr)

/-- For fixed time `u ∈ [0,T]`, `(z,z') ↦ E_a(X_u(z,z'))` is continuous, hence measurable. -/
lemma sdt_sdyE_continuous_pair {T : ℝ} {g : ℝ → Phase → ℝ} {K : Pos → Pos}
    {Φ : ℝ → ℝ → Phase → Phase} (hfr : sun_KernelSoftVlasovFrameOn K T g Φ)
    {u : ℝ} (hu : u ∈ softTimeInterval T) (a : ℝ) {d : ℝ} (hd : 0 < d) :
    Continuous (fun p : Phase × Phase => sdyE a d (sdyX Φ u p.1 p.2)) := by
  have hj := sdt_sdyE_joint_continuousOn hfr a hd
  have hc : Continuous (fun p : Phase × Phase => ((u, p.1, p.2) : ℝ × Phase × Phase)) := by fun_prop
  have hS : ∀ p : Phase × Phase, ((u, p.1, p.2) : ℝ × Phase × Phase) ∈
      (softTimeInterval T) ×ˢ ((Set.univ : Set Phase) ×ˢ (Set.univ : Set Phase)) :=
    fun p => ⟨hu, Set.mem_univ _, Set.mem_univ _⟩
  have h := hj.comp_continuous hc hS
  exact h

/-- Measurability of `(z,z') ↦ E_a(X_u(z,z'))` for fixed `u ∈ [0,T]`. -/
lemma sdt_sdyE_measurable_pair {T : ℝ} {g : ℝ → Phase → ℝ} {K : Pos → Pos}
    {Φ : ℝ → ℝ → Phase → Phase} (hfr : sun_KernelSoftVlasovFrameOn K T g Φ)
    {u : ℝ} (hu : u ∈ softTimeInterval T) (a : ℝ) {d : ℝ} (hd : 0 < d) :
    Measurable (fun p : Phase × Phase => sdyE a d (sdyX Φ u p.1 p.2)) :=
  (sdt_sdyE_continuous_pair hfr hu a hd).measurable

/-- For fixed `u ∈ [0,T]` and `z`, the map `z' ↦ X_u(z,z')` is continuous, hence measurable. -/
lemma sdt_sdyX_continuous_right {T : ℝ} {g : ℝ → Phase → ℝ} {K : Pos → Pos}
    {Φ : ℝ → ℝ → Phase → Phase} (hfr : sun_KernelSoftVlasovFrameOn K T g Φ)
    {u : ℝ} (hu : u ∈ softTimeInterval T) (z : Phase) :
    Continuous (fun z' : Phase => sdyX Φ u z z') := by
  unfold sdyX position
  have h0 : Continuous (fun w : Phase => Φ u 0 w) := sdt_flow_cont_fwd hfr hu
  exact (continuous_fst.comp (h0.comp continuous_const)).sub
    (continuous_fst.comp (h0.comp continuous_id))

/-- For fixed `u ∈ [0,T]` and `z`, `z' ↦ E_a(X_u(z,z'))` is continuous, hence measurable. -/
lemma sdt_sdyE_measurable_right {T : ℝ} {g : ℝ → Phase → ℝ} {K : Pos → Pos}
    {Φ : ℝ → ℝ → Phase → Phase} (hfr : sun_KernelSoftVlasovFrameOn K T g Φ)
    {u : ℝ} (hu : u ∈ softTimeInterval T) (z : Phase) (a : ℝ) {d : ℝ} (hd : 0 < d) :
    Measurable (fun z' : Phase => sdyE a d (sdyX Φ u z z')) :=
  ((sdt_sdyE_continuous a hd).comp (sdt_sdyX_continuous_right hfr hu z)).measurable

end RieszChaos.ProofsB
