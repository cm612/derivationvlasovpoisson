module

public import RieszChaos.ProofsB.SoftReverse.Sde3Deriv
public import RieszChaos.ProofsB.SoftReverse.Sde3Cont
public import RieszChaos.ProofsB.SoftReverse.Sde3Flow
public import RieszChaos.ProofsB.SoftReverse.SdkBound

/-! # The integrand `B` of the second order identity: derivative and uniform bound (prefix `sde3_`)

`sde3B O t Z s` is the integrand `B(s)` of `hid` in `sde2_expansion`. `sde3_F_hasDeriv_B` says that
`s ↦ pKA(P_{s,t})(ξ_s)` has derivative `sde3B O t Z s` on `(0,T)`; `sde3_B_bound` bounds `B` there,
using the uniform phase-derivative bound `hL` of `O.P`. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.ProofsB.SoftUniform

/-- The integrand `B(s)` of the second order identity (the right side of `hid`). -/
noncomputable def sde3B {C₁ d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {N : ℕ} (S : ℝ → Config N → Config N)
    (O : SdyOps C₁ d T (vlasovMeasure g 0) (sdyW χ d g Φ)) (t : ℝ) (Z : Config N) (s : ℝ) : ℝ :=
  -pairKernelAverage (sdyB χ d g Φ s) (sdeξ Φ S s Z)
    - ∫ z, (∫ z', O.P s t z z' * sdyW χ d g Φ s z z' ∂(vlasovMeasure g 0)) ∂(vlasovMeasure g 0)
    + sdeErr χ d g Φ (vlasovMeasure g 0) (sdyW χ d g Φ) s (O.P s t) (sdeξ Φ S s Z)

/-- Derivative of `s ↦ pKA(P_{s,t})(ξ_s)` is the integrand `B`. -/
theorem sde3_F_hasDeriv_B {C C₁ d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {N : ℕ} {S : ℝ → Config N → Config N}
    (hD : SdyData C d T χ g Φ) (hS : IsRegularisedParticleFlow χ d S)
    (O : SdyOps C₁ d T (vlasovMeasure g 0) (sdyW χ d g Φ))
    (Z : Config N) {t : ℝ} (ht : t ∈ softTimeInterval T) {r : ℝ} (hr : r ∈ Ioo 0 T) :
    HasDerivAt (fun s => pairKernelAverage (O.P s t) (sdeξ Φ S s Z)) (sde3B S O t Z r) r :=
  sde3_F_hasDeriv hD hS O Z ht hr

/-- Abstract sum bound over a finset. -/
lemma sde3_abs_sum_le {α : Type*} (s : Finset α) (g : α → ℝ) {m : ℝ} (hm : ∀ a, |g a| ≤ m)
    (hm0 : 0 ≤ m) : |∑ a ∈ s, g a| ≤ (s.card : ℝ) * m := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have := Finset.sum_le_card_nsmul s (fun a => |g a|) m (fun a _ => hm a)
  simpa [nsmul_eq_mul] using this

lemma sde3_erase_card_le {N : ℕ} (i : Fin N) : ((Finset.univ.erase i).card : ℝ) ≤ N := by
  have h : (Finset.univ.erase i).card ≤ N := by
    simpa using (Finset.card_erase_le (s := (Finset.univ : Finset (Fin N))) (a := i))
  exact_mod_cast h

lemma sde3_erase_sum_le {N : ℕ} (i : Fin N) (g : Fin N → ℝ) {m : ℝ} (hm : ∀ j, |g j| ≤ m)
    (hm0 : 0 ≤ m) : |∑ j ∈ Finset.univ.erase i, g j| ≤ N * m :=
  (sde3_abs_sum_le _ g hm hm0).trans (mul_le_mul_of_nonneg_right (sde3_erase_card_le i) hm0)

lemma sde3_univ_sum_le {N : ℕ} (g : Fin N → ℝ) {m : ℝ} (hm : ∀ j, |g j| ≤ m) (hm0 : 0 ≤ m) :
    |∑ j : Fin N, g j| ≤ N * m := by
  have h := sde3_abs_sum_le Finset.univ g hm hm0
  simp only [Finset.card_univ, Fintype.card_fin] at h
  exact h

/-- Triple sum `∑_i ∑_{j≠i} ∑_{k≠i}` of a uniformly bounded term. -/
lemma sde3_triple_le {N : ℕ} (f : Fin N → Fin N → Fin N → ℝ) {m : ℝ} (hf : ∀ i j k, |f i j k| ≤ m)
    (hm0 : 0 ≤ m) :
    |∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i, f i j k| ≤ N * (N * (N * m)) :=
  sde3_univ_sum_le _ (fun i => sde3_erase_sum_le i _ (fun j => sde3_erase_sum_le i _
    (fun k => hf i j k) hm0) (by positivity)) (by positivity)

/-- Double sum `∑_i ∑_{j≠i}` of a uniformly bounded term. -/
lemma sde3_double_le {N : ℕ} (f : Fin N → Fin N → ℝ) {m : ℝ} (hf : ∀ i j, |f i j| ≤ m) (hm0 : 0 ≤ m) :
    |∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, f i j| ≤ N * (N * m) :=
  sde3_univ_sum_le _ (fun i => sde3_erase_sum_le i _ (fun j => hf i j) hm0) (by positivity)

/-- **Uniform bound of the integrand.** Under the phase-derivative bound `hL`, `B` is bounded on
`(0,T)`, uniformly in the time `r`. -/
theorem sde3_B_bound {C C₁ d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {N : ℕ} {S : ℝ → Config N → Config N}
    (hD : SdyData C d T χ g Φ) (O : SdyOps C₁ d T (vlasovMeasure g 0) (sdyW χ d g Φ))
    (Z : Config N) {t : ℝ} (ht : t ∈ softTimeInterval T)
    (hL : ∃ L : ℝ, ∀ s ∈ softTimeInterval T, ∀ z z' : Phase,
      ‖fderiv ℝ (fun p : Phase × Phase => O.P s t p.1 p.2) (z, z')‖ ≤ L) :
    ∃ M : ℝ, ∀ r ∈ Ioo 0 T, |sde3B S O t Z r| ≤ M := by
  obtain ⟨L, hLb⟩ := hL
  have h0 : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, hD.T_pos.le⟩
  have : IsProbabilityMeasure (vlasovMeasure g 0) := hD.prob 0 h0
  obtain ⟨C1, hC1, hW⟩ := sdk_W_bound C
  have hdpos := hD.d_pos
  have hBw : 0 ≤ C1 / d ^ 2 := by positivity
  have hCp : 0 ≤ C₁ / d := (abs_nonneg _).trans (O.P_sup 0 h0 t ht 0 0)
  have hC0 : 0 ≤ C := le_trans zero_le_one hD.C_one
  have hKb : 0 ≤ C * (C * (1 / d ^ 2) + C) := by positivity
  have hEb : 0 ≤ C * C := by positivity
  have hWb : ∀ s ∈ softTimeInterval T, ∀ a b : Phase, |sdyW χ d g Φ s a b| ≤ C1 / d ^ 2 :=
    fun s hs a b => (hW d T χ g Φ hD s hs a b).2
  have hPb : ∀ s ∈ softTimeInterval T, ∀ a b : Phase, |O.P s t a b| ≤ C₁ / d :=
    fun s hs a b => O.P_sup s hs t ht a b
  refine ⟨(N : ℝ) * (2 * (C1 / d ^ 2)) + (C₁ / d) * (C1 / d ^ 2)
      + ((N : ℝ) ^ 2)⁻¹ * (N * (N * (N * (L * (C * (C * (1 / d ^ 2) + C))))))
      + ((N : ℝ) ^ 2)⁻¹ * (N * (N * (L * (C * C))))
      + N * ((C1 / d ^ 2) * (C₁ / d) + (C₁ / d) * (C1 / d ^ 2))
      + (C₁ / d) * (C1 / d ^ 2), fun r hr => ?_⟩
  have hrI : r ∈ softTimeInterval T := Ioo_subset_Icc_self hr
  -- the pieces
  have hsdyB : ∀ a b : Phase, |sdyB χ d g Φ r a b| ≤ 2 * (C1 / d ^ 2) := by
    intro a b
    unfold sdyB
    have h1 := hWb r hrI a b
    have h2 := hWb r hrI b a
    have := abs_add_le (sdyW χ d g Φ r a b) (sdyW χ d g Φ r b a)
    linarith
  have hA0 : |pairKernelAverage (sdyB χ d g Φ r) (sdeξ Φ S r Z)| ≤ N * (2 * (C1 / d ^ 2)) :=
    sde3_abs_pKA_le _ _ (by positivity) hsdyB
  have hinner : ∀ z : Phase, |∫ z', O.P r t z z' * sdyW χ d g Φ r z z' ∂(vlasovMeasure g 0)|
      ≤ (C₁ / d) * (C1 / d ^ 2) := by
    intro z
    refine sde3_abs_integral_le _ (fun z' => ?_)
    rw [abs_mul]
    exact mul_le_mul (hPb r hrI z z') (hWb r hrI z z') (abs_nonneg _) hCp
  have hQW : |∫ z, (∫ z', O.P r t z z' * sdyW χ d g Φ r z z' ∂(vlasovMeasure g 0)) ∂(vlasovMeasure g 0)|
      ≤ (C₁ / d) * (C1 / d ^ 2) :=
    sde3_abs_integral_le _ hinner
  have hTQ : |pairKernelAverage (sdeTQ (vlasovMeasure g 0) (sdyW χ d g Φ) r (O.P r t)) (sdeξ Φ S r Z)|
      ≤ N * ((C1 / d ^ 2) * (C₁ / d) + (C₁ / d) * (C1 / d ^ 2)) :=
    sde3_abs_pKA_le _ _ (by positivity)
      (fun a b => sde3_TQ_abs_le hBw hCp hWb hPb hrI a b)
  have hQdiff : Differentiable ℝ (fun p : Phase × Phase => O.P r t p.1 p.2) :=
    (O.P_C1 r hrI t ht).differentiable one_ne_zero
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hLb r hrI 0 0)
  have hD1 : ∀ a b v : Phase, ∀ K' : ℝ, 0 ≤ K' → ‖v‖ ≤ K' → |sdeD1 (O.P r t) a b v| ≤ L * K' := by
    intro a b v K' hK' hv
    have hop := sde3_sdeD1_norm_le (O.P r t) hQdiff a b (hLb r hrI a b)
    rw [← Real.norm_eq_abs]
    calc ‖sdeD1 (O.P r t) a b v‖ ≤ ‖sdeD1 (O.P r t) a b‖ * ‖v‖ := (sdeD1 (O.P r t) a b).le_opNorm v
      _ ≤ L * K' := mul_le_mul hop hv (norm_nonneg _) hL0
  have hT1 : ∀ i j k : Fin N, |sdeD1 (O.P r t) (sdeξ Φ S r Z i) (sdeξ Φ S r Z j)
      (sdeK χ d g Φ r (sdeξ Φ S r Z i) (sdeξ Φ S r Z k))| ≤ L * (C * (C * (1 / d ^ 2) + C)) :=
    fun i j k => hD1 _ _ _ _ hKb (sde3_sdeK_norm_le hD hr _ _)
  have hT2 : ∀ i j : Fin N, |sdeD1 (O.P r t) (sdeξ Φ S r Z i) (sdeξ Φ S r Z j)
      (sdeE χ d g Φ r (sdeξ Φ S r Z i))| ≤ L * (C * C) :=
    fun i j => hD1 _ _ _ _ hEb (sde3_sdeE_norm_le hD hr _)
  have hS1 : |((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i,
      sdeD1 (O.P r t) (sdeξ Φ S r Z i) (sdeξ Φ S r Z j)
        (sdeK χ d g Φ r (sdeξ Φ S r Z i) (sdeξ Φ S r Z k))|
      ≤ ((N : ℝ) ^ 2)⁻¹ * (N * (N * (N * (L * (C * (C * (1 / d ^ 2) + C)))))) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (sde3_triple_le
      (fun i j k => sdeD1 (O.P r t) (sdeξ Φ S r Z i) (sdeξ Φ S r Z j)
        (sdeK χ d g Φ r (sdeξ Φ S r Z i) (sdeξ Φ S r Z k))) hT1 (by positivity)) (by positivity)
  have hS2 : |((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
      sdeD1 (O.P r t) (sdeξ Φ S r Z i) (sdeξ Φ S r Z j) (sdeE χ d g Φ r (sdeξ Φ S r Z i))|
      ≤ ((N : ℝ) ^ 2)⁻¹ * (N * (N * (L * (C * C)))) := by
    rw [abs_mul, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (sde3_double_le
      (fun i j => sdeD1 (O.P r t) (sdeξ Φ S r Z i) (sdeξ Φ S r Z j) (sdeE χ d g Φ r (sdeξ Φ S r Z i)))
      hT2 (by positivity)) (by positivity)
  obtain ⟨a1, a2⟩ := abs_le.mp hA0
  obtain ⟨b1, b2⟩ := abs_le.mp hQW
  obtain ⟨c1, c2⟩ := abs_le.mp hTQ
  obtain ⟨e1, e2⟩ := abs_le.mp hS1
  obtain ⟨f1, f2⟩ := abs_le.mp hS2
  have hC : |∫ z, (∫ z', O.P r t z z' * sdyW χ d g Φ r z z' ∂(vlasovMeasure g 0)) ∂(vlasovMeasure g 0)|
      ≤ (C₁ / d) * (C1 / d ^ 2) := hQW
  unfold sde3B sdeErr
  rw [abs_le]
  constructor <;> linarith

end RieszChaos.ProofsB
