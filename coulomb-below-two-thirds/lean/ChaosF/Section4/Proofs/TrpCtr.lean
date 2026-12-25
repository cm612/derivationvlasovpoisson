module
public import ChaosF.Section4.Proofs.TrpBounds
public import ChaosF.Section4.Proofs.TrpAsm
public import ChaosF.Section4.Proofs.PriceColourSum
public import ChaosF.Section4.Proofs.PriceColourTest
public import ChaosF.Section4.Proofs.PriceImpulseUnion
public import ChaosF.Section4.Proofs.TrpCtrB
public import ChaosF.Section4.Proofs.TrpCtrA
public import ChaosF.Section4.Proofs.TrpCtrC

/-! # `triple_sum_test`, the centred part: the pieces of the proof of `TrpCentredStmt` (helper prefix `ctr_`) -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
open scoped ENNReal

variable {N : ℕ} {E : Env} {pad Cf cf CK : ℝ} {I : Step N} {χ : ℝ → ℝ} {K : Pos → Pos} {g : Phase → Phase → ℝ}

/-- The column of the colouring `c` over the list `G`. -/
noncomputable def ctrX (I : Step N) (E : Env) (χ : ℝ → ℝ) (K : Pos → Pos) (back : Bool) (g : Phase → Phase → ℝ)
    (c : Fin N → Bool) (G : Finset (Fin N)) (Z : Config N) (j : Fin N) : ℝ :=
  trpX (RepulsiveChaos.markLaw E.f (I.from' back)) (trpNu I) (trpM I E χ K back g)
    (fun Z t i => trpP I E χ back (priceFirst c) Z t i) I.h (G.filter fun i => c i = true) Z j

/-- **C1, the colouring identity.** -/
theorem ctr_colour (back : Bool) (G : Finset (Fin N)) (Z : Config N)
    (hadd : ∀ (t : ℝ) (i : Fin N) (S : Finset (Fin N)),
      trpP I E χ back S Z t i = ∑ k ∈ S.erase i, trpP I E χ back {k} Z t i)
    (hint : ∀ i j k : Fin N, Integrable (fun t => (trpM I E χ K back g t (Z i) (Z j) -
      trpD (RepulsiveChaos.markLaw E.f (I.from' back)) (trpM I E χ K back g) t (Z i)) (trpP I E χ back {k} Z t i)) (trpNu I)) :
    trpCentredSum I E χ K back g Z G =
      8 * ((2 : ℝ) ^ N)⁻¹ * ∑ c : Fin N → Bool, ∑ j ∈ G.filter (fun j => c j = false), ctrX I E χ K back g c G Z j := by
  set W : Fin N → Fin N → Fin N → ℝ := fun i j k => I.h * ∫ t,
    (trpM I E χ K back g t (Z i) (Z j) - trpD (RepulsiveChaos.markLaw E.f (I.from' back)) (trpM I E χ K back g) t (Z i))
      (trpP I E χ back {k} Z t i) ∂(trpNu I) with hW
  have hT : ∀ i j, trpT I E χ back (fun t => trpM I E χ K back g t (Z i) (Z j) -
      trpD (RepulsiveChaos.markLaw E.f (I.from' back)) (trpM I E χ K back g) t (Z i)) Z i j
      = ∑ k ∈ (univ.erase i).erase j, W i j k := by
    intro i j
    have hsplit : ∀ t, trpP I E χ back ((univ.erase i).erase j) Z t i
        = ∑ k ∈ (univ.erase i).erase j, trpP I E χ back {k} Z t i := fun t => by
      rw [hadd, Finset.erase_eq_of_notMem (by simp)]
    unfold trpT
    simp only [hsplit, map_sum]
    rw [integral_finsetSum _ (fun k _ => hint i j k), Finset.mul_sum]
  have hX : ∀ c j, ctrX I E χ K back g c G Z j
      = ∑ i ∈ G.filter (fun i => c i = true), ∑ k ∈ (priceFirst c).erase i, W i j k := by
    intro c j
    have hs : ∀ t i, trpP I E χ back (priceFirst c) Z t i
        = ∑ k ∈ (priceFirst c).erase i, trpP I E χ back {k} Z t i := fun t i => hadd t i _
    unfold ctrX trpX
    simp only [hs, map_sum]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ (fun k _ => hint i j k), Finset.mul_sum]
  unfold trpCentredSum
  simp only [hT, hX]
  exact ctrA_triple G W

/-- **C2, the data of the concentration estimate.** -/
theorem ctr_data (hE : E.Good pad Cf cf) (ht : I.InTime E.T) (hχ : RadialCutoff χ) (back : Bool)
    (hK : TrpKernel (E.ε N) CK K) (hC : 0 ≤ CK) (hε : 0 < E.ε N) (hε1 : E.ε N ≤ 1) (hr : 0 < trpRs E N)
    (hrε : trpRs E N ≤ E.ε N) (hg : ∀ z z', |g z z'| ≤ 1) (hgm : Measurable (Function.uncurry g))
    (hN : 2 ≤ N) (hbig : 32 + 2 * Cf ≤ (N : ℝ)) (hR : 0 < Step.dFlat N) (hRN : (N : ℝ)⁻¹ ≤ Step.dFlat N)
    (hh : 0 < I.h) : ∃ MB : ℝ, ∀ (c : Fin N → Bool) (G : Finset (Fin N)),
    TrpCenData (RepulsiveChaos.markLaw E.f (I.from' back)) (trpM I E χ K back g)
      (fun Z t i => trpP I E χ back (priceFirst c) Z t i) (priceFirst c) (G.filter fun i => c i = true)
      (G.filter fun j => c j = false) MB (I.h * (N : ℝ) ^ 5) := by
  obtain ⟨MB, hMB⟩ := trpM_bounded hE ht hχ back hK hC hε hε1 hr hrε hg
  refine ⟨MB, fun c G => ?_⟩
  refine ⟨trpM_meas hE ht hχ back hgm, hMB, fun i => (trpP_meas hE ht hχ back hN hbig hR hRN hε hh _ i).1,
    fun Z t i => (trpP_meas hE ht hχ back hN hbig hR hRN hε hh _ i).2 Z t, ?_, ?_, ?_⟩
  · intro Z Z' hZ t i hi
    have hiS : i ∈ priceFirst c := by
      rw [Finset.mem_filter] at hi
      simp only [priceFirst, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hi.2
    have hrow : (fun v => priceExtRow I E χ (Step.dFlat N) back (priceFirst c) Z v i) =
        (fun v => priceExtRow I E χ (Step.dFlat N) back (priceFirst c) Z' v i) := by
      funext v
      simp only [priceExtRow, outRow]
      apply Finset.sum_congr rfl
      intro k hk
      rw [hZ k (Finset.mem_of_mem_erase hk), hZ i hiS]
    unfold trpP
    rw [hrow]
  · intro i hi
    rw [Finset.mem_filter] at hi
    simp only [priceFirst, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hi.2
  · rw [Finset.disjoint_left]
    intro i hi hj
    simp only [priceFirst, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
    rw [hi] at hj
    exact Bool.noConfusion hj.2

/-- **C3, the deterministic bounds of the columns and of the variance.** `s` bounds the impulses, `V₀` the rows, `D₁` the mean kernel, `W₂` the Gram rows. -/
theorem ctr_det {μ : Measure Phase} [IsProbabilityMeasure μ] {ν : Measure ℝ} [IsFiniteMeasure ν]
    {M : ℝ → Phase → Phase → (Pos →L[ℝ] ℝ)} {P : (Fin N → Phase) → ℝ → Fin N → Pos} {C A B : Finset (Fin N)}
    {MB PB : ℝ} (h : ℝ) (hh : 0 ≤ h) (H : TrpCenData μ M P C A B MB PB) (V : Phase → Phase → ℝ)
    (hV : ∀ z w, V z w = h * ∫ t, ‖M t z w‖ ∂ν) (hVs : ∀ z w, V z w = V w z) (Z : Fin N → Phase)
    (s : Fin N → ℝ) (hs : ∀ i ∈ A, ∀ t, ‖P Z t i‖ ≤ s i) (D₁ V₀ W₂ s₀ Q : ℝ)
    (hD : ∀ z, h * ∫ t, (∫ w, ‖M t z w‖ ∂μ) ∂ν ≤ D₁) (hs₀ : ∀ i ∈ A, s i ≤ s₀) (hs0 : ∀ i, 0 ≤ s i)
    (hrow : ∀ j ∈ B, ∑ i ∈ A, V (Z j) (Z i) ≤ V₀) (hQ : ∑ i ∈ A, s i ^ 2 ≤ Q)
    (hgram : ∀ i ∈ A, ∑ l ∈ A, (N : ℝ) * ∫ u, V (Z i) u * V (Z l) u ∂μ ≤ W₂)
    (hs00 : 0 ≤ s₀) (hW0 : 0 ≤ W₂) :
    (∀ j ∈ B, |trpX μ ν M P h A Z j| ≤ s₀ * (V₀ + N * D₁)) ∧
      trpVar μ ν M P h A B Z ≤ Q * (W₂ + 3 * (N : ℝ) ^ 2 * D₁ ^ 2) := by
  have hM := H.M_meas
  have hb := H.M_bound
  obtain ⟨z0, -⟩ := nonempty_of_measure_ne_zero (μ := μ) (s := Set.univ) (by simp)
  have hD0 : 0 ≤ D₁ :=
    le_trans (mul_nonneg hh (integral_nonneg fun t => integral_nonneg fun w => norm_nonneg _)) (hD z0)
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hc : (A.card : ℝ) ≤ N := by exact_mod_cast (Finset.card_le_univ A).trans (by simp)
  have hB : (B.card : ℝ) ≤ N := by exact_mod_cast (Finset.card_le_univ B).trans (by simp)
  have hcd := trp_cen_det (μ := μ) (ν := ν) h hh H (fun z w => h * ∫ t, ‖M t z w - trpD μ M t z‖ ∂ν)
    (fun z w => rfl) Z s hs
  obtain ⟨hc1, hc2⟩ := hcd
  beta_reduce at hc1 hc2
  have hVnn : ∀ z w, 0 ≤ V z w := fun z w => by rw [hV z w]; exact ctrB_V_nonneg h hh z w
  have hcen : ∀ z w, h * ∫ t, ‖M t z w - trpD μ M t z‖ ∂ν ≤ V z w + D₁ := fun z w => by
    rw [hV z w]; exact ctrB_cen_le hM hb h hh D₁ hD z w
  have hVfun : ∀ z, V z = fun w => h * ∫ t, ‖M t z w‖ ∂ν := fun z => funext (hV z)
  have hVmeas : ∀ z, Measurable (V z) := fun z => by rw [hVfun z]; exact ctrB_V_meas hM h z
  have hVbd : ∀ z w, |V z w| ≤ |h| * (MB * ν.real Set.univ) := fun z w => by
    rw [hV z w]; exact ctrB_V_bound hb h z w
  have hVI : ∀ z, Integrable (V z) μ := fun z => ctrB_int_bdd (hVmeas z) (fun w => hVbd z w)
  have hVVI : ∀ z z', Integrable (fun w => V z w * V z' w) μ := fun z z' =>
    ctrB_int_bdd ((hVmeas z).mul (hVmeas z')) (C := (|h| * (MB * ν.real Set.univ)) * (|h| * (MB * ν.real Set.univ)))
      fun w => by
        rw [abs_mul]
        exact mul_le_mul (hVbd z w) (hVbd z' w) (abs_nonneg _) ((abs_nonneg _).trans (hVbd z w))
  have hV1D : ∀ z, ∫ w, V z w ∂μ ≤ D₁ := fun z => by
    simp only [hV]; exact ctrB_int_V_le hM hb h D₁ hD z
  refine ⟨fun j hj => ?_, ?_⟩
  · refine (hc1 j).trans ?_
    have hterm : ∀ i ∈ A, (h * ∫ t, ‖M t (Z i) (Z j) - trpD μ M t (Z i)‖ ∂ν) * s i
        ≤ (V (Z j) (Z i) + D₁) * s₀ := by
      intro i hi
      have h1 : h * ∫ t, ‖M t (Z i) (Z j) - trpD μ M t (Z i)‖ ∂ν ≤ V (Z j) (Z i) + D₁ := by
        have h0 := hcen (Z i) (Z j)
        rw [hVs (Z i) (Z j)] at h0; exact h0
      have h2 : 0 ≤ V (Z j) (Z i) + D₁ := add_nonneg (hVnn _ _) hD0
      calc (h * ∫ t, ‖M t (Z i) (Z j) - trpD μ M t (Z i)‖ ∂ν) * s i
          ≤ (V (Z j) (Z i) + D₁) * s i := mul_le_mul_of_nonneg_right h1 (hs0 i)
        _ ≤ (V (Z j) (Z i) + D₁) * s₀ := mul_le_mul_of_nonneg_left (hs₀ i hi) h2
    have hX := hrow j hj
    have hcD : (A.card : ℝ) * D₁ ≤ N * D₁ := mul_le_mul_of_nonneg_right hc hD0
    calc ∑ i ∈ A, (h * ∫ t, ‖M t (Z i) (Z j) - trpD μ M t (Z i)‖ ∂ν) * s i
        ≤ ∑ i ∈ A, (V (Z j) (Z i) + D₁) * s₀ := Finset.sum_le_sum hterm
      _ = (∑ i ∈ A, V (Z j) (Z i) + (A.card : ℝ) * D₁) * s₀ := by
          rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ = s₀ * (∑ i ∈ A, V (Z j) (Z i) + (A.card : ℝ) * D₁) := mul_comm _ _
      _ ≤ s₀ * (V₀ + N * D₁) := mul_le_mul_of_nonneg_left (by linarith) hs00
  · -- the variance
    set G : Fin N → Fin N → ℝ := fun i l => ∫ w, (h * ∫ t, ‖M t (Z i) w - trpD μ M t (Z i)‖ ∂ν) *
      (h * ∫ t, ‖M t (Z l) w - trpD μ M t (Z l)‖ ∂ν) ∂μ with hGdef
    set T := ∫ w, (∑ i ∈ A, (h * ∫ t, ‖M t (Z i) w - trpD μ M t (Z i)‖ ∂ν) * s i) ^ 2 ∂μ with hTdef
    set K := W₂ + 3 * (N : ℝ) ^ 2 * D₁ ^ 2 with hKdef
    have hK0 : 0 ≤ K := add_nonneg hW0 (by positivity)
    have hVp : ∀ z, Measurable fun w => h * ∫ t, ‖M t z w - trpD μ M t z‖ ∂ν := fun z => ctrB_Vp_meas hM h z
    have hVpB : ∀ z w, |h * ∫ t, ‖M t z w - trpD μ M t z‖ ∂ν| ≤ |h| * (2 * MB * ν.real Set.univ) :=
      fun z w => ctrB_Vp_bound hb h z w
    have hVpI' : ∀ z z', Integrable (fun w => (h * ∫ t, ‖M t z w - trpD μ M t z‖ ∂ν) *
        (h * ∫ t, ‖M t z' w - trpD μ M t z'‖ ∂ν)) μ := by
      intro z z'
      refine ctrB_int_bdd ((hVp z).mul (hVp z'))
        (C := (|h| * (2 * MB * ν.real Set.univ)) * (|h| * (2 * MB * ν.real Set.univ))) (fun w => ?_)
      rw [abs_mul]
      have hC0 : 0 ≤ |h| * (2 * MB * ν.real Set.univ) := (abs_nonneg _).trans (hVpB z w)
      exact mul_le_mul (hVpB z w) (hVpB z' w) (abs_nonneg _) hC0
    have hquad : T ≤ ∑ i ∈ A, ∑ l ∈ A, (s i ^ 2 + s l ^ 2) / 2 * G i l :=
      ctrB_quad A (fun i w => h * ∫ t, ‖M t (Z i) w - trpD μ M t (Z i)‖ ∂ν) s
        (fun i w => ctrB_Vp_nonneg h hh (Z i) w) (fun i l => hVpI' (Z i) (Z l))
    have hGsym : ∀ i l, G i l = G l i := fun i l => by
      simp only [hGdef]; congr 1; funext w; exact mul_comm _ _
    have hT1 : T ≤ ∑ i ∈ A, ∑ l ∈ A, s i ^ 2 * G i l := hquad.trans (ctrB_sym A G hGsym s).le
    have hGi : ∀ i ∈ A, (N : ℝ) * ∑ l ∈ A, G i l ≤ K := by
      intro i hi
      rw [Finset.mul_sum]
      calc ∑ l ∈ A, (N : ℝ) * G i l
          ≤ ∑ l ∈ A, (N : ℝ) * (∫ u, V (Z i) u * V (Z l) u ∂μ + 3 * D₁ ^ 2) := by
            refine Finset.sum_le_sum fun l _ => ?_
            refine mul_le_mul_of_nonneg_left ?_ hN0
            exact ctrB_gram (fun w => h * ∫ t, ‖M t (Z i) w - trpD μ M t (Z i)‖ ∂ν)
              (fun w => h * ∫ t, ‖M t (Z l) w - trpD μ M t (Z l)‖ ∂ν) (V (Z i)) (V (Z l)) D₁ hD0
              (fun w => ctrB_Vp_nonneg h hh (Z i) w)
              (fun w => ctrB_Vp_nonneg h hh (Z l) w) (fun w => hcen (Z i) w) (fun w => hcen (Z l) w)
              (hVI _) (hVI _) (hVVI _ _) (hV1D _) (hV1D _)
        _ = ∑ l ∈ A, (N : ℝ) * ∫ u, V (Z i) u * V (Z l) u ∂μ + (A.card : ℝ) * (3 * N * D₁ ^ 2) := by
            simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ W₂ + N * (3 * N * D₁ ^ 2) :=
            add_le_add (hgram i hi) (mul_le_mul_of_nonneg_right hc (by positivity))
        _ = K := by rw [hKdef]; ring
    have hT0 : 0 ≤ T := integral_nonneg fun w => sq_nonneg _
    calc trpVar μ ν M P h A B Z ≤ ∑ j ∈ B, T := hc2
      _ = (B.card : ℝ) * T := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ N * T := mul_le_mul_of_nonneg_right hB hT0
      _ ≤ N * ∑ i ∈ A, ∑ l ∈ A, s i ^ 2 * G i l := mul_le_mul_of_nonneg_left hT1 hN0
      _ = ∑ i ∈ A, s i ^ 2 * ((N : ℝ) * ∑ l ∈ A, G i l) := by
          simp only [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => by ring
      _ ≤ ∑ i ∈ A, s i ^ 2 * K := Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hGi i hi) (sq_nonneg _)
      _ = (∑ i ∈ A, s i ^ 2) * K := by rw [Finset.sum_mul]
      _ ≤ Q * K := mul_le_mul_of_nonneg_right hQ hK0

/-- **C4, exponents**: the bounds of C3 are below the thresholds of `trp_cen` with `γ = 20000 η`, `θ = 100315 η`, `b = h`. -/
theorem ctr_num (Cb : ℝ) (m : ℕ) : ∃ N₀ : ℕ, ∀ (E : Env) (N : ℕ), N₀ ≤ N → (N : ℝ) ^ (-E.β) = E.ε N →
    2 / 5 < E.β → E.β ≤ 739 / 1000 → ∀ I : Step N, I.h = scH N →
    let L := Cb * logScale N ^ m
    let D₁ := L * |charge N| * I.h ^ 2 * (E.ε N) ^ (-(1 / 10000 : ℝ))
    (L * I.h * a0 (Step.dFlat N) N) * (L * trpW I E + N * D₁) ≤ I.h * (N : ℝ) ^ (-(20000 * eta)) ∧
      (L * I.h) * (L * N * trpW I E * D₁ + 3 * (N : ℝ) ^ 2 * D₁ ^ 2) ≤
        (N : ℝ) ^ (100315 * eta - 20000 * eta) * I.h ^ 2 := by
  obtain ⟨N₁, hN₁⟩ := ctrC_L Cb m
  refine ⟨max N₁ (2 ^ 1000), fun E N hN hε _ hβ2 I hh => ?_⟩
  dsimp only
  have hN' : 2 ^ 1000 ≤ N := le_trans (le_max_right _ _) hN
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : 2 ≤ N := le_trans (Nat.le_self_pow (by norm_num) 2) hN'
  have hη : eta = 1 / 1000000 := rfl
  have hx : (2 : ℝ) ^ (1000 : ℕ) ≤ (N : ℝ) := by exact_mod_cast hN'
  have hx1 : (1 : ℝ) ≤ N := le_trans (one_le_pow₀ (by norm_num)) hx
  have hx0 : (0 : ℝ) < N := lt_of_lt_of_le one_pos hx1
  have hL := hN₁ N hN1
  have hs : I.h = (N : ℝ) ^ (-(260880 * eta)) := hh.trans (ctrC_scH N)
  have hs0 : 0 < I.h := by rw [hs]; exact Real.rpow_pos_of_pos hx0 _
  have hW := ctrC_trpW I E hN2 hε.symm hh
  have hεpos : 0 ≤ E.ε N := by rw [← hε]; positivity
  have hcharge : charge N = (N : ℝ)⁻¹ := rfl
  have hc : |charge N| = (N : ℝ)⁻¹ := by rw [hcharge]; exact abs_of_nonneg (by positivity)
  have hW0 : 0 ≤ trpW I E := by rw [hW]; positivity
  have hW' : trpW I E ≤ (N : ℝ) ^ (217130 * eta) := by
    rw [hW]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by rw [hη]; linarith [hβ2])
  have hE' : (E.ε N) ^ (-(1 / 10000 : ℝ)) ≤ (N : ℝ) ^ (74 * eta) := by
    rw [← hε, ← Real.rpow_mul hx0.le]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by rw [hη]; linarith [hβ2])
  have hE0 : 0 ≤ (E.ε N) ^ (-(1 / 10000 : ℝ)) := Real.rpow_nonneg hεpos _
  have ha0 := ctrC_a0 N hN2
  refine ctrC_key (N : ℝ) (Cb * logScale N ^ m) I.h (a0 (Step.dFlat N) N) (trpW I E)
    ((E.ε N) ^ (-(1 / 10000 : ℝ))) (Cb * logScale N ^ m * |charge N| * I.h ^ 2 * (E.ε N) ^ (-(1 / 10000 : ℝ)))
    hx hL hs hs0 ha0.1 ha0.2 hW0 hW' hE0 hE' ?_
  rw [hc]
  field_simp

/-- **C5, the average over the colourings**: outside `ε 2^N` colourings the column sum is `< b`, always it is `≤ P`. -/
theorem ctr_average (F : (Fin N → Bool) → ℝ) (Bd : Finset (Fin N → Bool)) (b P ε : ℝ) (hb : 0 ≤ b) (hP : 0 ≤ P)
    (hgood : ∀ c ∉ Bd, |F c| ≤ b) (hall : ∀ c, |F c| ≤ P) (hBd : (Bd.card : ℝ) ≤ ε * 2 ^ N) :
    |8 * ((2 : ℝ) ^ N)⁻¹ * ∑ c, F c| ≤ 8 * (b + ε * P) := by
  have hcard : (Finset.univ : Finset (Fin N → Bool)).card = 2 ^ N := by
    simp [Finset.card_univ, Fintype.card_bool, Fintype.card_fin]
  have hpos : (0 : ℝ) < 2 ^ N := by positivity
  have hsplit : ∑ c, F c = ∑ c ∈ Finset.univ \ Bd, F c + ∑ c ∈ Bd, F c := by
    have := Finset.sum_sdiff (f := F) (Finset.subset_univ Bd)
    linarith
  have h1 : |∑ c ∈ Bd, F c| ≤ (Bd.card : ℝ) * P := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun c _ => hall c).trans ?_
    simp
  have h2 : |∑ c ∈ Finset.univ \ Bd, F c| ≤ ((2 : ℝ) ^ N) * b := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun c hc => hgood c (Finset.mem_sdiff.1 hc).2).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have hc : ((Finset.univ \ Bd).card : ℝ) ≤ 2 ^ N := by
      exact_mod_cast (Finset.card_le_card (Finset.sdiff_subset)).trans hcard.le
    nlinarith
  have hBdP : (Bd.card : ℝ) * P ≤ ε * 2 ^ N * P := mul_le_mul_of_nonneg_right hBd hP
  have htot : |∑ c, F c| ≤ 2 ^ N * (b + ε * P) := by
    rw [hsplit]
    refine (abs_add_le _ _).trans ?_
    nlinarith
  have hfac : |8 * ((2 : ℝ) ^ N)⁻¹ * ∑ c, F c| = 8 * ((2 : ℝ) ^ N)⁻¹ * |∑ c, F c| := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8), abs_inv, abs_of_pos hpos]
  rw [hfac]
  have hinv : ((2 : ℝ) ^ N)⁻¹ * 2 ^ N = 1 := inv_mul_cancel₀ hpos.ne'
  calc 8 * ((2 : ℝ) ^ N)⁻¹ * |∑ c, F c| ≤ 8 * ((2 : ℝ) ^ N)⁻¹ * (2 ^ N * (b + ε * P)) := by
        apply mul_le_mul_of_nonneg_left htot; positivity
    _ = 8 * (b + ε * P) := by
        field_simp

end ChaosF.Proofs
