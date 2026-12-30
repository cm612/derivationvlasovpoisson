module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section4.Proofs.TrpTop
public import ChaosF.Section4.Proofs.TrpBounds
public import ChaosF.Section4.Proofs.TrpAsm
public import ChaosF.Section4.Proofs.TrpMeanKerA
public import ChaosF.Section4.Proofs.TrpMeanKerB
public import ChaosF.Section4.Proofs.TrpMeanKerC
public import ChaosF.Section4.Proofs.TrpExtA
public import ChaosF.Section4.Proofs.TrpPassB

/-! # `trp_mean_stmt`, step (3): the two-mark kernel `𝒦` of the main term

`trpPK t z z'` is the position impulse of the single source `z'` on the target `z`, written as a function
of the two marks: it is the summand of `priceExtRow` for `S = {k}` (`trpP_single_eq`). -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical

/-- For `k ≠ i` the source `k` alone gives the impulse `trpPK` of the marks of `i` and `k`. -/
theorem trpP_single_eq {N : ℕ} (I : Step N) (E : Env) (χ : ℝ → ℝ) (back : Bool) (Z : Config N) (t : ℝ)
    {i k : Fin N} (hki : k ≠ i) :
    trpP I E χ back {k} Z t i = trpPK I E χ back t (Z i) (Z k) := by
  have hs : ({k} : Finset (Fin N)).erase i = {k} := Finset.erase_eq_of_notMem (by simpa using hki.symm)
  simp only [trpP, trpPK, priceExtRow, outRow, hs, Finset.sum_singleton]

/-- The two-mark kernel of the main term: `𝒦(z,z') = N h ∫ trpD(t,z)(𝒫(t,z,z')) dν(t)`. -/
noncomputable def trpKer {N : ℕ} (I : Step N) (E : Env) (χ : ℝ → ℝ) (K : Pos → Pos) (back : Bool)
    (g : Phase → Phase → ℝ) (z z' : Phase) : ℝ :=
  (N : ℝ) * I.h * ∫ t, trpD (RepulsiveChaos.markLaw E.f (I.from' back)) (trpM I E χ K back g) t z
    (trpPK I E χ back t z z') ∂(trpNu I)

/-- The configuration with `z` at the label `0` and `z'` at the other labels. -/
noncomputable def trpPair {N : ℕ} (z z' : Phase) : Config N := fun j => if (j : ℕ) = 0 then z else z'

theorem trpPair_meas {N : ℕ} : Measurable fun p : Phase × Phase => trpPair (N := N) p.1 p.2 := by
  refine measurable_pi_iff.2 fun j => ?_
  by_cases h : (j : ℕ) = 0
  · simp only [trpPair, h, ite_true]; exact measurable_fst
  · simp only [trpPair, h, ite_false]; exact measurable_snd

theorem trpPK_eq_pair {N : ℕ} (hN : 2 ≤ N) (I : Step N) (E : Env) (χ : ℝ → ℝ) (back : Bool) (t : ℝ)
    (z z' : Phase) :
    trpPK I E χ back t z z' = trpP I E χ back {(⟨1, by omega⟩ : Fin N)} (trpPair z z') t ⟨0, by omega⟩ := by
  have hki : (⟨1, by omega⟩ : Fin N) ≠ ⟨0, by omega⟩ := fun h => by simp [Fin.ext_iff] at h
  rw [trpP_single_eq I E χ back (trpPair z z') t hki]
  simp [trpPair]

/-- Joint measurability of the single-source impulse in the time and the two marks. -/
theorem trpPK_meas {N : ℕ} {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (I : Step N) (ht : I.InTime E.T)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (back : Bool) (hN : 2 ≤ N) (hbig : 32 + 2 * Cf ≤ (N : ℝ))
    (hRN : (N : ℝ)⁻¹ ≤ Step.dFlat N) (hh : 0 < I.h) :
    Measurable (fun x : (Phase × Phase) × ℝ => trpPK I E χ back x.2 x.1.1 x.1.2) := by
  have hR := trp_dFlat_pos hN
  have he : 0 < E.ε N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hm := (trpP_meas hE ht hχ back hN hbig hR hRN he hh {(⟨1, by omega⟩ : Fin N)} ⟨0, by omega⟩).1
  have hc : Measurable fun x : (Phase × Phase) × ℝ => ((trpPair x.1.1 x.1.2 : Config N), x.2) :=
    ((trpPair_meas (N := N)).comp measurable_fst).prodMk measurable_snd
  have key : (fun x : (Phase × Phase) × ℝ => trpPK I E χ back x.2 x.1.1 x.1.2) =
      (fun x : Config N × ℝ => trpP I E χ back {(⟨1, by omega⟩ : Fin N)} x.1 x.2 ⟨0, by omega⟩) ∘
        (fun x : (Phase × Phase) × ℝ => ((trpPair x.1.1 x.1.2 : Config N), x.2)) := by
    funext x
    exact trpPK_eq_pair hN I E χ back x.2 x.1.1 x.1.2
  rw [key]
  exact hm.comp hc

/-- Joint measurability of the two-mark kernel (`trpM`, `trpPK` are measurable in the time and the marks). -/
theorem trpKer_meas {N : ℕ} {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (I : Step N) (ht : I.InTime E.T)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (K : Pos → Pos) (back : Bool) (g : Phase → Phase → ℝ)
    (hg : Measurable (Function.uncurry g)) (hN : 2 ≤ N) (hbig : 32 + 2 * Cf ≤ (N : ℝ))
    (hRN : (N : ℝ)⁻¹ ≤ Step.dFlat N) (hh : 0 < I.h) :
    Measurable (fun x : Phase × Phase => trpKer I E χ K back g x.1 x.2) := by
  have hM := trpM_meas hE ht hχ back hg (K := K)
  have : IsProbabilityMeasure (RepulsiveChaos.markLaw E.f (I.from' back)) :=
    (dns_markLaw_facts hE.data.toDensData _ (trp_from_padded hE I ht back)).1
  have hD := trpD_meas (μ := RepulsiveChaos.markLaw E.f (I.from' back)) hM
  have hPK := trpPK_meas hE I ht χ hχ back hN hbig hRN hh
  have hDq : Measurable fun q : (Phase × Phase) × ℝ =>
      trpD (RepulsiveChaos.markLaw E.f (I.from' back)) (trpM I E χ K back g) q.2 q.1.1 :=
    hD.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))
  have hev : Continuous (fun p : (Pos →L[ℝ] ℝ) × Pos => p.1 p.2) := continuous_fst.clm_apply continuous_snd
  have hevm : Measurable fun q : (Phase × Phase) × ℝ =>
      trpD (RepulsiveChaos.markLaw E.f (I.from' back)) (trpM I E χ K back g) q.2 q.1.1
        (trpPK I E χ back q.2 q.1.1 q.1.2) :=
    hev.measurable.comp (hDq.prodMk hPK)
  have hint := (hevm.stronglyMeasurable.integral_prod_right' (ν := trpNu I)).measurable
  unfold trpKer
  exact (measurable_const.mul hint)

/-- Uniform pointwise bound: `|𝒦| ≤ C N h³ q² ε^{-δ} / d♭²` (`trp_meanK` for `trpD`, `trp_one` for `𝒫`). -/
theorem trpKer_bound (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf CK : ℝ) (hC : 0 ≤ CK) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ (I : Step N) (back : Bool) (K : Pos → Pos) (g : Phase → Phase → ℝ),
        TrpHyp I E T CK K g → ∀ z z' : Phase,
          |trpKer I E χ K back g z z'| ≤
            C * (N : ℝ) * I.h ^ 3 * |charge N| ^ 2 * (E.ε N) ^ (-(1 / 10000 : ℝ)) / (Step.dFlat N) ^ 2 := by
  obtain ⟨C₁, hC₁, N₁, hK⟩ := trp_meanK χ hχ T pad Cf cf CK hC
  obtain ⟨C₂, hC₂, N₂, hO⟩ := trp_one χ hχ T pad Cf cf
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, max N₁ N₂, fun E hE hT N hN hN2 I back K g H z z' => ?_⟩
  have hN₁ : N₁ ≤ N := le_of_max_le_left hN
  have hN₂ : N₂ ≤ N := le_of_max_le_right hN
  have hε : 0 ≤ E.ε N := (Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _).le
  have hh0 : 0 ≤ I.h := by linarith [H.time.order, H.time.length]
  have hNh : 0 ≤ (N : ℝ) * I.h := mul_nonneg (by positivity) hh0
  have hq : 0 ≤ |charge N| := abs_nonneg _
  have hDb : ∀ t, ‖trpD (RepulsiveChaos.markLaw E.f (I.from' back)) (trpM I E χ K back g) t z‖ ≤
      C₁ * |charge N| * (E.ε N) ^ (-(1 / 10000 : ℝ)) := fun t =>
    (norm_integral_le_integral_norm (fun w => trpM I E χ K back g t z w)).trans (hK E hE hT N hN₁ hN2 I back K g H t z)
  have hPK : ∀ t, ‖trpPK I E χ back t z z'‖ ≤ C₂ * I.h * |charge N| / (Step.dFlat N) ^ 2 := fun t => by
    rw [trpPK_eq_pair hN2 I E χ back t z z']
    exact hO E hE hT N hN₂ hN2 I back H.time _ _ _ t
  have hB0 : 0 ≤ (C₁ * |charge N| * (E.ε N) ^ (-(1 / 10000 : ℝ))) * (C₂ * I.h * |charge N| / (Step.dFlat N) ^ 2) :=
    mul_nonneg (mul_nonneg (mul_nonneg hC₁.le hq) (Real.rpow_nonneg hε _))
      (div_nonneg (mul_nonneg (mul_nonneg hC₂.le hh0) hq) (sq_nonneg _))
  have hFt : ∀ t, ‖trpD (RepulsiveChaos.markLaw E.f (I.from' back)) (trpM I E χ K back g) t z
      (trpPK I E χ back t z z')‖ ≤
      (C₁ * |charge N| * (E.ε N) ^ (-(1 / 10000 : ℝ))) * (C₂ * I.h * |charge N| / (Step.dFlat N) ^ 2) :=
    fun t => (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul (hDb t) (hPK t) (norm_nonneg _)
      (mul_nonneg (mul_nonneg hC₁.le hq) (Real.rpow_nonneg hε _)))
  have hI : |∫ t, trpD (RepulsiveChaos.markLaw E.f (I.from' back)) (trpM I E χ K back g) t z
      (trpPK I E χ back t z z') ∂(trpNu I)| ≤
      ((C₁ * |charge N| * (E.ε N) ^ (-(1 / 10000 : ℝ))) * (C₂ * I.h * |charge N| / (Step.dFlat N) ^ 2)) * I.h := by
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_of_norm_le_const (ae_of_all _ hFt)).trans ?_
    exact mul_le_mul_of_nonneg_left (trpNu_real_le H.time) hB0
  unfold trpKer
  rw [abs_mul, abs_of_nonneg hNh]
  refine (mul_le_mul_of_nonneg_left hI hNh).trans_eq ?_
  ring

/-- The pointwise `z'`-integrated bound on the trpD factor `trpD(t,z)` (`trp_meanK`). -/
theorem trpKer_D_bound (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf CK : ℝ) (hC : 0 ≤ CK) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ N₁ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T →
      ∀ N : ℕ, N₁ ≤ N → 2 ≤ N → ∀ (I : Step N) (back : Bool) (K : Pos → Pos) (g : Phase → Phase → ℝ),
        TrpHyp I E T CK K g → ∀ (t : ℝ) (z : Phase),
          ‖trpD (RepulsiveChaos.markLaw E.f (I.from' back)) (trpM I E χ K back g) t z‖
            ≤ C₁ * |charge N| * (E.ε N) ^ (-(1 / 10000 : ℝ)) := by
  obtain ⟨C₁, hC₁, N₁, hK⟩ := trp_meanK χ hχ T pad Cf cf CK hC
  exact ⟨C₁, hC₁, N₁, fun E hE hT N hN hN2 I back K g H t z =>
    (norm_integral_le_integral_norm _).trans (hK E hE hT N hN hN2 I back K g H t z)⟩

/-- Row and column means: `∫ |𝒦(z,z')| dμ(z') ≤ M` and the same in the other variable, `M = C N h³ q² ε^{-δ}`. -/
theorem trpKer_mean_abs (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf CK : ℝ) (hC : 0 ≤ CK) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ (I : Step N) (back : Bool) (K : Pos → Pos) (g : Phase → Phase → ℝ),
        TrpHyp I E T CK K g → ∀ z : Phase,
          (∫ z', |trpKer I E χ K back g z z'| ∂(RepulsiveChaos.markLaw E.f (I.from' back))
              ≤ C * (N : ℝ) * I.h ^ 3 * |charge N| ^ 2 * (E.ε N) ^ (-(1 / 10000 : ℝ))) ∧
          (∫ z', |trpKer I E χ K back g z' z| ∂(RepulsiveChaos.markLaw E.f (I.from' back))
              ≤ C * (N : ℝ) * I.h ^ 3 * |charge N| ^ 2 * (E.ε N) ^ (-(1 / 10000 : ℝ))) := by
  obtain ⟨C₁, hC₁, N₁, hD⟩ := trpKer_D_bound χ hχ T pad Cf cf CK hC
  refine ⟨C₁ * (|RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol) + 1| + 2 * |Cf| + 1),
    mul_pos hC₁ (by positivity), N₁, fun E hE hT N hN₁ hN2 I back K g H => ?_⟩
  intro z
  have ht : I.InTime E.T := hT ▸ H.time
  have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hq0 : 0 ≤ |charge N| := abs_nonneg _
  have hqN : |charge N| = (N : ℝ)⁻¹ := by
    rw [show charge N = (N : ℝ)⁻¹ from rfl, abs_of_nonneg (by positivity)]
  have hε : 0 < E.ε N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hεδ : 0 ≤ (E.ε N) ^ (-(1 / 10000 : ℝ)) := Real.rpow_nonneg hε.le _
  have hCf : 0 ≤ Cf := (norm_nonneg _).trans (ro_E_bound hE.data (trp_ro_padded hE I ht back 0) 0)
  have hd := trp_dFlat_pos hN2
  have hh0 : 0 ≤ I.h := by linarith [ht.order, ht.length]
  have hNinv : ((N : ℝ) - 1)⁻¹ ≤ 2 * |charge N| := by
    rw [hqN]
    have hNne : (N : ℝ) * (N : ℝ)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
    have hpos : 0 < (N : ℝ) - 1 := by linarith
    rw [inv_eq_one_div, div_le_iff₀ hpos]
    nlinarith [mul_nonneg (sub_nonneg.mpr h2) (inv_nonneg.mpr (show (0 : ℝ) ≤ N by positivity))]
  set c : ℝ := C₁ * |charge N| * (E.ε N) ^ (-(1 / 10000 : ℝ)) with hcdef
  have hc0 : 0 ≤ c := mul_nonneg (mul_nonneg hC₁.le hq0) hεδ
  have hpt : ∀ z z' : Phase, |trpKer I E χ K back g z z'| ≤
      ((N : ℝ) * I.h * c * I.h) * ∫ u, trpG χ E Cf I back z z' u ∂(trpNu I) := by
    intro z z'
    have hJ0 : 0 ≤ ∫ u, trpG χ E Cf I back z z' u ∂(trpNu I) :=
      integral_nonneg fun u => (trpg_bd hE I ht χ hχ back hN2 z z' u).1
    have hFt : ∀ t : ℝ, ‖trpD (RepulsiveChaos.markLaw E.f (I.from' back)) (trpM I E χ K back g) t z
        (trpPK I E χ back t z z')‖ ≤ c * ∫ u, trpG χ E Cf I back z z' u ∂(trpNu I) := fun t =>
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (hD E hE hT N hN₁ hN2 I back K g H t z) (trpg_pk_le hE I ht χ hχ back hN2 t z z')
          (norm_nonneg _) hc0)
    have hI : |∫ t, trpD (RepulsiveChaos.markLaw E.f (I.from' back)) (trpM I E χ K back g) t z
        (trpPK I E χ back t z z') ∂(trpNu I)| ≤ (c * ∫ u, trpG χ E Cf I back z z' u ∂(trpNu I)) * I.h := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const (ae_of_all _ hFt)).trans ?_
      exact mul_le_mul_of_nonneg_left (trpNu_real_le ht) (mul_nonneg hc0 hJ0)
    have hNh : 0 ≤ (N : ℝ) * I.h := mul_nonneg (by positivity) hh0
    unfold trpKer
    rw [abs_mul, abs_of_nonneg hNh]
    refine (mul_le_mul_of_nonneg_left hI hNh).trans_eq ?_
    ring
  have hint : Integrable (fun z' : Phase => ∫ u, trpG χ E Cf I back z z' u ∂(trpNu I))
      (RepulsiveChaos.markLaw E.f (I.from' back)) :=
    (trpg_prod_int hE I ht χ hχ back hN2 z).integral_prod_left
  have hA : ∫ z', |trpKer I E χ K back g z z'| ∂(RepulsiveChaos.markLaw E.f (I.from' back))
      ≤ ∫ z', ((N : ℝ) * I.h * c * I.h) * ∫ u, trpG χ E Cf I back z z' u ∂(trpNu I)
        ∂(RepulsiveChaos.markLaw E.f (I.from' back)) :=
    integral_mono_of_nonneg (ae_of_all _ fun z' => abs_nonneg _) (hint.const_mul _) (ae_of_all _ fun z' => hpt z z')
  rw [integral_const_mul] at hA
  have hJ := trpg_J_le hE I ht χ hχ back hN2 z
  have hQ : (|charge N| * |RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol) + 1|
      + ((N : ℝ) - 1)⁻¹ * Cf) ≤ |charge N| * (|RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol) + 1| + 2 * |Cf|) := by
    have h1 : ((N : ℝ) - 1)⁻¹ * Cf ≤ 2 * |charge N| * |Cf| :=
      (mul_le_mul hNinv (le_abs_self Cf) hCf (by positivity)).trans_eq (by ring)
    nlinarith
  have hN0 : (0 : ℝ) ≤ N := by positivity
  have hW : 0 ≤ (N : ℝ) * I.h ^ 3 * |charge N| ^ 2 * (E.ε N) ^ (-(1 / 10000 : ℝ)) :=
    mul_nonneg (mul_nonneg (mul_nonneg hN0 (pow_nonneg hh0 3)) (sq_nonneg _)) hεδ
  have hK1 : 0 ≤ (N : ℝ) * I.h * c * I.h := mul_nonneg (mul_nonneg (mul_nonneg hN0 hh0) hc0) hh0
  have hmain : ((N : ℝ) * I.h * c * I.h) * ∫ z', (∫ u, trpG χ E Cf I back z z' u ∂(trpNu I))
      ∂(RepulsiveChaos.markLaw E.f (I.from' back))
      ≤ C₁ * (|RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol) + 1| + 2 * |Cf| + 1) * (N : ℝ) * I.h ^ 3
          * |charge N| ^ 2 * (E.ε N) ^ (-(1 / 10000 : ℝ)) := by
    have hb := mul_le_mul_of_nonneg_left (hJ.trans (mul_le_mul_of_nonneg_right hQ hh0)) hK1
    have hW' : 0 ≤ (N : ℝ) * I.h ^ 3 * |charge N| ^ 2 * (E.ε N) ^ (-(1 / 10000 : ℝ)) := hW
    calc _ ≤ ((N : ℝ) * I.h * c * I.h) * ((|charge N| * (|RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol) + 1|
            + 2 * |Cf|)) * I.h) := hb
      _ = (C₁ * (|RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol) + 1| + 2 * |Cf|))
            * ((N : ℝ) * I.h ^ 3 * |charge N| ^ 2 * (E.ε N) ^ (-(1 / 10000 : ℝ))) := by
          rw [hcdef]; ring
      _ ≤ C₁ * (|RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol) + 1| + 2 * |Cf| + 1) * (N : ℝ) * I.h ^ 3
            * |charge N| ^ 2 * (E.ε N) ^ (-(1 / 10000 : ℝ)) := by
          have h4 : C₁ * (|RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol) + 1| + 2 * |Cf|)
              ≤ C₁ * (|RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol) + 1| + 2 * |Cf| + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) hC₁.le
          have := mul_le_mul_of_nonneg_right h4 hW'
          linarith [this]
  refine ⟨?_, ?_⟩
  · exact hA.trans hmain
  · have hfun : (fun z' : Phase => ∫ u, trpG χ E Cf I back z' z u ∂(trpNu I))
        = (fun z' : Phase => ∫ u, trpG χ E Cf I back z z' u ∂(trpNu I)) :=
      funext fun z' => integral_congr_ae (ae_of_all _ fun u => trpg_symm χ E Cf I back z z' u)
    have hint2 : Integrable (fun z' : Phase => ∫ u, trpG χ E Cf I back z' z u ∂(trpNu I))
        (RepulsiveChaos.markLaw E.f (I.from' back)) := by
      rw [hfun]; exact hint
    have hA2 : ∫ z', |trpKer I E χ K back g z' z| ∂(RepulsiveChaos.markLaw E.f (I.from' back))
        ≤ ∫ z', ((N : ℝ) * I.h * c * I.h) * ∫ u, trpG χ E Cf I back z' z u ∂(trpNu I)
          ∂(RepulsiveChaos.markLaw E.f (I.from' back)) :=
      integral_mono_of_nonneg (ae_of_all _ fun z' => abs_nonneg _) (hint2.const_mul _)
        (ae_of_all _ fun z' => hpt z' z)
    rw [integral_const_mul, hfun] at hA2
    exact hA2.trans hmain

/-- Mean over the second mark: `|∫ 𝒦(z,z') dμ(z')| ≤ β`, `β = C N h³ q² ε^{-δ} (d♭ + q)` (`xt_mean_field`, one `q` from `trpD`). -/
theorem trpKer_mean_bias (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf CK : ℝ) (hC : 0 ≤ CK) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ (I : Step N) (back : Bool) (K : Pos → Pos) (g : Phase → Phase → ℝ),
        TrpHyp I E T CK K g → ∀ z : Phase,
          |∫ z', trpKer I E χ K back g z z' ∂(RepulsiveChaos.markLaw E.f (I.from' back))|
            ≤ C * (N : ℝ) * I.h ^ 3 * |charge N| ^ 2 * (E.ε N) ^ (-(1 / 10000 : ℝ)) *
                (Step.dFlat N + |charge N|) := by
  obtain ⟨C₁, hC₁, N₁, hD⟩ := trpKer_D_bound χ hχ T pad Cf cf CK hC
  obtain ⟨C₂, hC₂, N₂, hO⟩ := trp_one χ hχ T pad Cf cf
  obtain ⟨Nc, hcore⟩ := trp_core_flat
  obtain ⟨Nb, hNb⟩ := exists_nat_ge (32 + 2 * Cf)
  refine ⟨C₁ * (|3 * RepulsiveChaos.ballVol * RepulsiveChaos.rhoBound Cf cf + 2 * Cf| + 1),
    mul_pos hC₁ (by positivity), max (max (max N₁ N₂) Nc) Nb, fun E hE hT N hN₀ hN2 I back K g H z => ?_⟩
  have hN₁ : N₁ ≤ N := by omega
  have hN₂ : N₂ ≤ N := by omega
  have hNc : Nc ≤ N := by omega
  have hNb' : Nb ≤ N := by omega
  have ht : I.InTime E.T := hT ▸ H.time
  have hεd : E.ε N ≤ Step.dFlat N / 16 := hcore N hNc hN2 E.β hE.beta
  have hh0 : 0 ≤ I.h := by linarith [ht.order, ht.length]
  have hbig : 32 + 2 * Cf ≤ (N : ℝ) := hNb.trans (by exact_mod_cast hNb')
  rcases hh0.eq_or_lt with h0 | hpos
  · simp [trpKer, ← h0]
  · haveI : IsProbabilityMeasure (RepulsiveChaos.markLaw E.f (I.from' back)) :=
      (dns_markLaw_facts hE.data.toDensData _ (trp_from_padded hE I ht back)).1
    have hR := (trp_dflat_facts hN2).2
    have hd := (trp_dflat_facts hN2).1
    have hε : 0 < E.ε N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
    have hεδ : 0 ≤ (E.ε N) ^ (-(1 / 10000 : ℝ)) := Real.rpow_nonneg hε.le _
    have hq0 : 0 ≤ |charge N| := abs_nonneg _
    have hN0 : (0 : ℝ) ≤ N := by positivity
    have hc0 : 0 ≤ C₁ * |charge N| * (E.ε N) ^ (-(1 / 10000 : ℝ)) := mul_nonneg (mul_nonneg hC₁.le hq0) hεδ
    have hM := trpM_meas hE ht hχ back H.meas (K := K)
    have hDm := trpD_meas (μ := RepulsiveChaos.markLaw E.f (I.from' back)) hM
    have hPKm := trpPK_meas hE I ht χ hχ back hN2 hbig hR hpos
    have hPKb : ∀ (t : ℝ) (z' : Phase), ‖trpPK I E χ back t z z'‖ ≤ C₂ * I.h * |charge N| / (Step.dFlat N) ^ 2 := by
      intro t z'
      rw [trpPK_eq_pair hN2 I E χ back t z z']
      exact hO E hE hT N hN₂ hN2 I back H.time _ _ _ t
    have hDb : ∀ t : ℝ, ‖trpD (RepulsiveChaos.markLaw E.f (I.from' back)) (trpM I E χ K back g) t z‖
        ≤ C₁ * |charge N| * (E.ε N) ^ (-(1 / 10000 : ℝ)) := fun t => hD E hE hT N hN₁ hN2 I back K g H t z
    have hDq : Measurable (fun p : Phase × ℝ => trpD (RepulsiveChaos.markLaw E.f (I.from' back))
        (trpM I E χ K back g) p.2 z) :=
      Measurable.comp (g := fun x : ℝ × Phase => trpD (RepulsiveChaos.markLaw E.f (I.from' back))
          (trpM I E χ K back g) x.1 x.2)
        (f := fun p : Phase × ℝ => (p.2, z)) hDm (measurable_snd.prodMk measurable_const)
    have hPKm' : Measurable (fun p : Phase × ℝ => trpPK I E χ back p.2 z p.1) :=
      Measurable.comp (g := fun x : (Phase × Phase) × ℝ => trpPK I E χ back x.2 x.1.1 x.1.2)
        (f := fun p : Phase × ℝ => ((z, p.1), p.2)) hPKm
        ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    have hev : Continuous (fun p : (Pos →L[ℝ] ℝ) × Pos => p.1 p.2) := continuous_fst.clm_apply continuous_snd
    have hF : Measurable (fun p : Phase × ℝ => trpD (RepulsiveChaos.markLaw E.f (I.from' back))
        (trpM I E χ K back g) p.2 z (trpPK I E χ back p.2 z p.1)) :=
      Measurable.comp (g := fun q : (Pos →L[ℝ] ℝ) × Pos => q.1 q.2)
        (f := fun p : Phase × ℝ => (trpD (RepulsiveChaos.markLaw E.f (I.from' back))
          (trpM I E χ K back g) p.2 z, trpPK I E χ back p.2 z p.1)) hev.measurable (hDq.prodMk hPKm')
    have hprod : Integrable (fun p : Phase × ℝ => trpD (RepulsiveChaos.markLaw E.f (I.from' back))
        (trpM I E χ K back g) p.2 z (trpPK I E χ back p.2 z p.1))
        ((RepulsiveChaos.markLaw E.f (I.from' back)).prod (trpNu I)) := by
      refine MeasureTheory.Integrable.of_bound hF.aestronglyMeasurable
        (C₁ * |charge N| * (E.ε N) ^ (-(1 / 10000 : ℝ)) * (C₂ * I.h * |charge N| / (Step.dFlat N) ^ 2))
        (ae_of_all _ fun p => ?_)
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (hDb p.2) (hPKb p.2 p.1) (norm_nonneg _) hc0)
    have hslice : ∀ t : ℝ, Integrable (fun z' : Phase => trpPK I E χ back t z z')
        (RepulsiveChaos.markLaw E.f (I.from' back)) := by
      intro t
      have hm : Measurable (fun z' : Phase => trpPK I E χ back t z z') :=
        Measurable.comp (g := fun x : (Phase × Phase) × ℝ => trpPK I E χ back x.2 x.1.1 x.1.2)
          (f := fun z' : Phase => ((z, z'), t)) hPKm
          ((measurable_const.prodMk measurable_id).prodMk measurable_const)
      exact MeasureTheory.Integrable.of_bound hm.aestronglyMeasurable _ (ae_of_all _ fun z' => hPKb t z')
    have hsw := integral_integral_swap (μ := RepulsiveChaos.markLaw E.f (I.from' back)) (ν := trpNu I)
      (f := fun z' t => trpD (RepulsiveChaos.markLaw E.f (I.from' back)) (trpM I E χ K back g) t z
        (trpPK I E χ back t z z')) hprod
    beta_reduce at hsw
    have hswap : ∫ z', trpKer I E χ K back g z z' ∂(RepulsiveChaos.markLaw E.f (I.from' back))
        = ((N : ℝ) * I.h) * ∫ t, trpD (RepulsiveChaos.markLaw E.f (I.from' back)) (trpM I E χ K back g) t z
          (∫ z', trpPK I E χ back t z z' ∂(RepulsiveChaos.markLaw E.f (I.from' back))) ∂(trpNu I) := by
      have e1 : ∀ z' : Phase, trpKer I E χ K back g z z'
          = (N : ℝ) * I.h * ∫ t, trpD (RepulsiveChaos.markLaw E.f (I.from' back)) (trpM I E χ K back g) t z
              (trpPK I E χ back t z z') ∂(trpNu I) := fun z' => rfl
      simp only [e1]
      rw [integral_const_mul, hsw]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun t => ?_)
      exact (trpD (RepulsiveChaos.markLaw E.f (I.from' back)) (trpM I E χ K back g) t z).integral_comp_comm
        (hslice t)
    have hNh : 0 ≤ (N : ℝ) * I.h := mul_nonneg hN0 hh0
    have hd' : 0 ≤ Step.dFlat N + |charge N| := add_nonneg hd.le hq0
    have hBb0 : 0 ≤ |3 * RepulsiveChaos.ballVol * RepulsiveChaos.rhoBound Cf cf + 2 * Cf| * |charge N|
        * (Step.dFlat N + |charge N|) * I.h :=
      mul_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) hq0) hd') hh0
    have hpk : ∀ t : ℝ, ‖trpD (RepulsiveChaos.markLaw E.f (I.from' back)) (trpM I E χ K back g) t z
        (∫ z', trpPK I E χ back t z z' ∂(RepulsiveChaos.markLaw E.f (I.from' back)))‖
        ≤ (C₁ * |charge N| * (E.ε N) ^ (-(1 / 10000 : ℝ))) * (|3 * RepulsiveChaos.ballVol * RepulsiveChaos.rhoBound Cf cf
          + 2 * Cf| * |charge N| * (Step.dFlat N + |charge N|) * I.h) := fun t =>
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (hDb t) (trpc_pk_mean_le hE I ht χ hχ back hN2 hεd t z) (norm_nonneg _) hc0)
    have hI : |∫ t, trpD (RepulsiveChaos.markLaw E.f (I.from' back)) (trpM I E χ K back g) t z
        (∫ z', trpPK I E χ back t z z' ∂(RepulsiveChaos.markLaw E.f (I.from' back))) ∂(trpNu I)|
        ≤ ((C₁ * |charge N| * (E.ε N) ^ (-(1 / 10000 : ℝ))) * (|3 * RepulsiveChaos.ballVol * RepulsiveChaos.rhoBound Cf cf
          + 2 * Cf| * |charge N| * (Step.dFlat N + |charge N|) * I.h)) * I.h := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le_const (ae_of_all _ hpk)).trans ?_
      exact mul_le_mul_of_nonneg_left (trpNu_real_le ht) (mul_nonneg hc0 hBb0)
    have hW : 0 ≤ (N : ℝ) * I.h ^ 3 * |charge N| ^ 2 * (E.ε N) ^ (-(1 / 10000 : ℝ)) * (Step.dFlat N + |charge N|) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hN0 (pow_nonneg hh0 3)) (sq_nonneg _)) hεδ) hd'
    rw [hswap, abs_mul, abs_of_nonneg hNh]
    calc _ ≤ ((N : ℝ) * I.h) * ((C₁ * |charge N| * (E.ε N) ^ (-(1 / 10000 : ℝ))) * (|3 * RepulsiveChaos.ballVol
          * RepulsiveChaos.rhoBound Cf cf + 2 * Cf| * |charge N| * (Step.dFlat N + |charge N|) * I.h) * I.h) :=
          mul_le_mul_of_nonneg_left hI hNh
      _ = (C₁ * |3 * RepulsiveChaos.ballVol * RepulsiveChaos.rhoBound Cf cf + 2 * Cf|)
            * ((N : ℝ) * I.h ^ 3 * |charge N| ^ 2 * (E.ε N) ^ (-(1 / 10000 : ℝ)) * (Step.dFlat N + |charge N|)) := by
          ring
      _ ≤ (C₁ * (|3 * RepulsiveChaos.ballVol * RepulsiveChaos.rhoBound Cf cf + 2 * Cf| + 1))
            * ((N : ℝ) * I.h ^ 3 * |charge N| ^ 2 * (E.ε N) ^ (-(1 / 10000 : ℝ)) * (Step.dFlat N + |charge N|)) := by
          have h4 : C₁ * |3 * RepulsiveChaos.ballVol * RepulsiveChaos.rhoBound Cf cf + 2 * Cf|
              ≤ C₁ * (|3 * RepulsiveChaos.ballVol * RepulsiveChaos.rhoBound Cf cf + 2 * Cf| + 1) :=
            mul_le_mul_of_nonneg_left (by linarith) hC₁.le
          exact mul_le_mul_of_nonneg_right h4 hW
      _ = C₁ * (|3 * RepulsiveChaos.ballVol * RepulsiveChaos.rhoBound Cf cf + 2 * Cf| + 1) * (N : ℝ) * I.h ^ 3
            * |charge N| ^ 2 * (E.ε N) ^ (-(1 / 10000 : ℝ)) * (Step.dFlat N + |charge N|) := by ring

end ChaosF.Proofs
