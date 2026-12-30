module

public import RieszChaos.ProofsB.SoftReverse.Sde3Pair
public import RieszChaos.ProofsB.SoftReverse.SdeLog
public import RieszChaos.ProofsB.SoftReverse.SdkWk2

/-! # The derivative of the pair statistic `F(s) = pKA(P_{s,t})(ξ_s)` (prefix `sde3_`, T5-T6)

* `sde3_sum_split`, `sde3_xi_expand`: finite-sum algebra;
* `sde3_F_hasDeriv`: for `s ∈ (0,T)`, `F` has derivative `B(s)`, the integrand of `sde2_expansion`
  (`hid`), i.e. `-pKA(sdyB)(ξ) - ∫∫P W + sdeErr`. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.ProofsB.SoftUniform

/-- The sum `N⁻¹ ∑_{i<j} (-H_{ij} + D_{ij})` splits into `-pKA(H)` and `N⁻¹ ∑_{i<j} D_{ij}`. -/
lemma sde3_sum_split {N : ℕ} (H : Phase → Phase → ℝ) (Dt : Fin N → Fin N → ℝ) (Z : Config N) :
    (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, (if i < j then -H (Z i) (Z j) + Dt i j else 0)
      = -pairKernelAverage H Z + (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, (if i < j then Dt i j else 0) := by
  unfold pairKernelAverage
  have hij : ∀ i j : Fin N, (if i < j then -H (Z i) (Z j) + Dt i j else 0)
      = -(if i < j then H (Z i) (Z j) else 0) + (if i < j then Dt i j else 0) := by
    intro i j
    split_ifs <;> ring
  simp only [hij, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  ring

/-- The velocity term `N⁻¹ ∑_i ∑_{j≠i} D₁Q(ξ_i,ξ_j)(N⁻¹ ∑_{k≠i} K(ξ_i,ξ_k) - N⁻¹ E(ξ_i))` is the
error functional part `N⁻² ∑∑∑ - N⁻² ∑∑`. -/
lemma sde3_xi_expand {N : ℕ} (Q : Phase → Phase → ℝ) (K : Phase → Phase → Phase) (E : Phase → Phase)
    (ξ : Fin N → Phase) :
    (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        sdeD1 Q (ξ i) (ξ j) ((N : ℝ)⁻¹ • ∑ k ∈ Finset.univ.erase i, K (ξ i) (ξ k) - (N : ℝ)⁻¹ • E (ξ i))
      = ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, ∑ k ∈ Finset.univ.erase i,
          sdeD1 Q (ξ i) (ξ j) (K (ξ i) (ξ k))
        - ((N : ℝ) ^ 2)⁻¹ * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, sdeD1 Q (ξ i) (ξ j) (E (ξ i)) := by
  have hlin : ∀ i j : Fin N, sdeD1 Q (ξ i) (ξ j)
      ((N : ℝ)⁻¹ • ∑ k ∈ Finset.univ.erase i, K (ξ i) (ξ k) - (N : ℝ)⁻¹ • E (ξ i))
      = (N : ℝ)⁻¹ * ∑ k ∈ Finset.univ.erase i, sdeD1 Q (ξ i) (ξ j) (K (ξ i) (ξ k))
        - (N : ℝ)⁻¹ * sdeD1 Q (ξ i) (ξ j) (E (ξ i)) := by
    intro i j
    rw [map_sub, map_smul, map_smul, map_sum, smul_eq_mul, smul_eq_mul]
  simp only [hlin, mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [show ((N : ℝ) ^ 2)⁻¹ = (N : ℝ)⁻¹ * (N : ℝ)⁻¹ by ring]
  ring

/-- Derivative of the pair statistic along generic particle paths with derivatives `xd`. -/
lemma sde3_F_deriv_gen {T t r : ℝ} {N : ℕ} {μ : Measure Phase} {W : ℝ → Phase → Phase → ℝ}
    {P : ℝ → ℝ → Phase → Phase → ℝ}
    (ht : t ∈ softTimeInterval T) (hr : r ∈ Ioo 0 T) (ξ : ℝ → Config N) (xd : Fin N → Phase)
    (hξd : ∀ i : Fin N, HasDerivAt (fun s => ξ s i) (xd i) r)
    (hPv : ∀ s ∈ softTimeInterval T, ∀ z z' : Phase,
      P s t z z' = ∫ u in s..t, sde3H μ W P t u (z, z'))
    (hHc : ContinuousOn (fun p : ℝ × (Phase × Phase) => sde3H μ W P t p.1 p.2)
      (softTimeInterval T ×ˢ (univ : Set (Phase × Phase))))
    (hsym : ∀ s ∈ softTimeInterval T, ∀ z z' : Phase, P s t z z' = P s t z' z)
    (hC1 : ∀ s ∈ softTimeInterval T, ContDiff ℝ 1 (fun p : Phase × Phase => P s t p.1 p.2)) :
    HasDerivAt (fun s => pairKernelAverage (P s t) (ξ s))
      ((N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, (if i < j then
        -sde3H μ W P t r (ξ r i, ξ r j)
          + (sdeD1 (P r t) (ξ r i) (ξ r j) (xd i) + sdeD1 (P r t) (ξ r j) (ξ r i) (xd j)) else 0)) r := by
  unfold pairKernelAverage
  have hpair : ∀ i j : Fin N, HasDerivAt (fun s => if i < j then P s t (ξ s i) (ξ s j) else 0)
      (if i < j then -sde3H μ W P t r (ξ r i, ξ r j)
          + (sdeD1 (P r t) (ξ r i) (ξ r j) (xd i) + sdeD1 (P r t) (ξ r j) (ξ r i) (xd j)) else 0) r := by
    intro i j
    split_ifs with hij
    · exact sde3_pair_hasDeriv ht hPv hHc hsym hC1 hr (hξd i) (hξd j)
    · exact hasDerivAt_const r 0
  have hsum := (HasDerivAt.sum (u := Finset.univ) (fun i _ =>
    HasDerivAt.sum (u := Finset.univ) (fun j _ => hpair i j))).const_mul ((N : ℝ)⁻¹)
  simpa only [Finset.sum_apply] using hsum

/-- **The derivative of the pair statistic.** For `r ∈ (0,T)`, `s ↦ pKA(P_{s,t})(ξ_s)` has
derivative `B(r) = -pKA(sdyB)(ξ_r) - ∫∫ P W + sdeErr`. -/
theorem sde3_F_hasDeriv {C C₁ d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    {N : ℕ} {S : ℝ → Config N → Config N}
    (hD : SdyData C d T χ g Φ) (hS : IsRegularisedParticleFlow χ d S)
    (O : SdyOps C₁ d T (vlasovMeasure g 0) (sdyW χ d g Φ))
    (Z : Config N) {t : ℝ} (ht : t ∈ softTimeInterval T) {r : ℝ} (hr : r ∈ Ioo 0 T) :
    HasDerivAt (fun s => pairKernelAverage (O.P s t) (sdeξ Φ S s Z))
      (-pairKernelAverage (sdyB χ d g Φ r) (sdeξ Φ S r Z)
        - ∫ z, (∫ z', O.P r t z z' * sdyW χ d g Φ r z z' ∂(vlasovMeasure g 0)) ∂(vlasovMeasure g 0)
        + sdeErr χ d g Φ (vlasovMeasure g 0) (sdyW χ d g Φ) r (O.P r t) (sdeξ Φ S r Z)) r := by
  have h0 : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, hD.T_pos.le⟩
  have : IsProbabilityMeasure (vlasovMeasure g 0) := hD.prob 0 h0
  obtain ⟨C1, hC1, hW⟩ := sdk_W_bound C
  have hdpos := hD.d_pos
  have hB0 : 0 ≤ C1 / d ^ 2 := by positivity
  have hCp0 : 0 ≤ C₁ / d := (abs_nonneg _).trans (O.P_sup t ht t ht 0 0)
  have hWb : ∀ s ∈ softTimeInterval T, ∀ a b : Phase, |sdyW χ d g Φ s a b| ≤ C1 / d ^ 2 :=
    fun s hs a b => (hW d T χ g Φ hD s hs a b).2
  have hHc := sde3_H_contOn (μ := vlasovMeasure g 0) ht hB0 hCp0 (sdk_W_jointCont hD) hWb O.P_cont
    (fun s hs a b => O.P_sup s hs t ht a b)
  have hG := sde3_F_deriv_gen (μ := vlasovMeasure g 0) (W := sdyW χ d g Φ) (P := O.P) ht hr
    (fun s => sdeξ Φ S s Z)
    (fun i => (N : ℝ)⁻¹ • ∑ k ∈ Finset.univ.erase i,
        sdeK χ d g Φ r (sdeξ Φ S r Z i) (sdeξ Φ S r Z k) - (N : ℝ)⁻¹ • sdeE χ d g Φ r (sdeξ Φ S r Z i))
    (fun i => sde_xi_deriv hD hS Z hr i)
    (fun s hs z z' => O.P_volterra s hs t ht z z')
    hHc (fun s hs z z' => O.P_symm s hs t ht z z') (fun s hs => O.P_C1 s hs t ht)
  convert hG using 1
  have hs1 := sde3_sum_split (fun a b => sde3H (vlasovMeasure g 0) (sdyW χ d g Φ) O.P t r (a, b))
    (fun i j => sdeD1 (O.P r t) (sdeξ Φ S r Z i) (sdeξ Φ S r Z j)
        ((N : ℝ)⁻¹ • ∑ k ∈ Finset.univ.erase i,
          sdeK χ d g Φ r (sdeξ Φ S r Z i) (sdeξ Φ S r Z k) - (N : ℝ)⁻¹ • sdeE χ d g Φ r (sdeξ Φ S r Z i))
      + sdeD1 (O.P r t) (sdeξ Φ S r Z j) (sdeξ Φ S r Z i)
        ((N : ℝ)⁻¹ • ∑ k ∈ Finset.univ.erase j,
          sdeK χ d g Φ r (sdeξ Φ S r Z j) (sdeξ Φ S r Z k) - (N : ℝ)⁻¹ • sdeE χ d g Φ r (sdeξ Φ S r Z j)))
    (sdeξ Φ S r Z)
  try simp only at hs1
  rw [hs1]
  have hs2 := sde_pair_sum (fun i j => sdeD1 (O.P r t) (sdeξ Φ S r Z i) (sdeξ Φ S r Z j)
    ((N : ℝ)⁻¹ • ∑ k ∈ Finset.univ.erase i,
      sdeK χ d g Φ r (sdeξ Φ S r Z i) (sdeξ Φ S r Z k) - (N : ℝ)⁻¹ • sdeE χ d g Φ r (sdeξ Φ S r Z i)))
  try simp only at hs2
  rw [hs2, sde3_xi_expand (O.P r t) (sdeK χ d g Φ r) (sdeE χ d g Φ r) (sdeξ Φ S r Z)]
  have hH : pairKernelAverage (fun a b => sde3H (vlasovMeasure g 0) (sdyW χ d g Φ) O.P t r (a, b))
      (sdeξ Φ S r Z) = pairKernelAverage (sdyB χ d g Φ r) (sdeξ Φ S r Z)
        - pairKernelAverage (sdeTQ (vlasovMeasure g 0) (sdyW χ d g Φ) r (O.P r t)) (sdeξ Φ S r Z) :=
    sde3_pKA_sub _ _ _
  rw [hH]
  unfold sdeErr
  ring

end RieszChaos.ProofsB
