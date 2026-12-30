module

public import ChaosF.Section7.Proofs.TutTest
public import ChaosF.Section7.Proofs.StgSrcB

public import ChaosF.Section7.Proofs.HatStrongFixedMass
public import ChaosF.Section7.Proofs.ArrHatGuarded
public import ChaosF.Section7.Proofs.ArrHatJoin
public import ChaosF.Section7.Proofs.StgSrcC

/-! # Translated hard-core count with an additive conflict penalty -/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory S6 S7
open scoped ENNReal

/-- The per-family mass bound (internal to `arr_probe_disjoint`), product form. -/
theorem w2_hat_strong_additive (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ : ℝ) (hκ : 1 ≤ κ) (n : ℕ) (a : ℝ) (ha : 0 < a) (q₀ : ℕ)
    (χ : ℝ→ℝ) (hχ : RadialCutoff χ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N), N₀ ≤ N →
      F.Setup L.I.a P Bs T pad Cf cf N → (∃ R, OutRestart P F L R) →
      ∀ (ι : Type) [Fintype ι], (Fintype.card ι : ℝ) ≤ (N : ℝ) ^ q₀ →
      ∀ (Q Q' : ι → (Fin (n + 2) → Phase) → Prop) (M : ι → ℝ),
        (∀ e, MeasurableSet {w | Q' e w} ∧
          (∀ w (ξ : Pos), ‖ξ‖ ≤ 3 → Q e w → Q' e (Function.update w 1 ((w 1).1 + scRf N • ξ, (w 1).2))) ∧
          0 ≤ M e ∧
          (N : ℝ≥0∞) ^ (n + 2) * (Measure.pi fun _ : Fin (n + 2) => RepulsiveChaos.markLaw F.E.f L.I.a)
            {w | Q' e w ∧ scBf N / 4 ≤ ‖(F.E.φ F.α L.I.a (w 0) - F.E.φ F.α L.I.a (w 1)).2‖ ∧
              ∃ t ∈ Icc F.α F.θ, L.I.b - scRf N / scBf N ≤ t ∧ t ≤ L.T' + scRf N / scBf N ∧
              ‖(F.E.φ t L.I.a (w 0) - F.E.φ t L.I.a (w 1)).1‖ ≤ 20 * scRf N} ≤ ENNReal.ofReal (M e)) →
        F.OffGood N L.I.a a fun Zh ξ =>
          let Z := shift Zh ξ
          ∃ O : Finset (Fin N), (O.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧
          ∀ e, ∀ z ∈ shells F.E N, ∀ 𝒮 : Finset (Fin (n+2) → Fin N),
            (∀ τ ∈ 𝒮, Function.Injective τ ∧ (∀ i, τ i ∉ O) ∧
              Fine F L false Z (arr_hat_y F L χ Zh Z) κ z (Icc L.I.b L.T') (τ 0) (τ 1) ∧ Q e fun r => Z (τ r)) →
            ∀ D : ℕ, (∀ τ ∈ 𝒮, ((𝒮.filter fun σ => ∃ a b, σ a = τ b).card : ℕ) ≤ D) →
              (𝒮.card : ℝ) ≤ C * ((z / scRf N) ^ 2 * M e + likelihoodScale N * (D + 1)) := by
  obtain ⟨C₀, hC₀, N₀, hfix⟩ := w2_hat_strong_fixed_mass P hP Bs T pad Cf cf κ χ hχ hκ
  obtain ⟨Cg,hCg,mg,Ng,hguard⟩ := arr_hat_guarded P hP Bs T pad Cf cf κ χ hχ hκ (a+1) (by linarith)
  obtain ⟨_,_,Nd,hden⟩ := offset_density_proof P hP Bs T pad Cf cf
  have hq0 : (0 : ℝ) ≤ q₀ := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = a + 10 * (q₀ : ℝ) + 10 * n + 40 + a := ⟨_, rfl⟩
  have hApos : 0 < A := by
    rw [hAdef]; have := abs_nonneg a; linarith [le_abs_self a]
  have hexp1 : 0 < Real.exp 1 := Real.exp_pos 1
  have hCpos : 0 < Cg + Real.exp 1 * C₀ + Real.exp 1 + A + 1 := by
    have := mul_pos hexp1 hC₀; linarith
  refine ⟨Cg + Real.exp 1 * C₀ + Real.exp 1 + A + 1, hCpos, mg, N₀ + Ng + Nd + 3, ?_⟩
  intro F N L hN hS hout ι _ hι Q Q' M hQ
  let μ := curJointLaw F N L.I.a
  obtain ⟨_,hfix'⟩ := hfix F N L (by omega) hS hout
  let W (e : ι) (z : ℝ) (τ : Fin (n+2) → Fin N) : Set (arr_hat_Space N) :=
    {p | arr_hat_event F L Bs χ (κ*z) (Q e) τ p}
  let Bad (e : ι) (z : ℝ) (m : ℝ) (k : ℕ) (D : ℝ) : Set (arr_hat_Space N) :=
    {p | ∃ S : Finset (Fin (n+2) → Fin N),
      (∀ τ ∈ S, Function.Injective τ ∧ p ∈ W e z τ) ∧
      (∀ τ ∈ S, ((S.filter fun σ => ∃ a b, σ a = τ b).card : ℝ) ≤ D) ∧
      Real.exp 1 * m + k * D ≤ (S.card : ℝ)}
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  obtain ⟨hlogp, hp1⟩ := tut_log_le_p N hN1
  have hratio := tut_ratio_le F.E.β hS.env.beta N hN1
  have hερ : F.E.ε N ≤ scRho N := hratio.2.1
  have hp0 : 0 ≤ likelihoodScale N := by linarith
  have hcardU : Fintype.card (Fin (n + 2) → Fin N) = N ^ (n + 2) := by simp
  -- the single-class, single-degree bound
  have hbad_le : ∀ e, ∀ z ∈ shells F.E N, ∀ D : ℕ,
      μ (Bad e z
        (C₀ * ((z / scRf N) ^ 2 * M e) + likelihoodScale N) ⌈A * likelihoodScale N⌉₊ (D : ℝ))
        ≤ ENNReal.ofReal (Real.exp (-(A * likelihoodScale N))) := by
    intro e z hz D
    have hm : 0 ≤ M e := (hQ e).2.2.1
    have hzI := tut_shell_mem F.E N z hz hερ
    have hx0 : 0 ≤ (z / scRf N) ^ 2 * M e := mul_nonneg (sq_nonneg _) hm
    let E := arr_probe_coarse N F L.I.a L.I.b L.T' (Q' e)
    let q := (Measure.pi fun _ : Fin (n+2) => RepulsiveChaos.markLaw F.E.f L.I.a) E
    have hq : (N : ℝ≥0∞)^(n+2)*q ≤ ENNReal.ofReal (M e) := (hQ e).2.2.2
    have hmean : (N : ℝ≥0∞) ^ (n + 2) * (ENNReal.ofReal (C₀ * (z / scRf N) ^ 2) * q) ≤
        ENNReal.ofReal (C₀ * ((z / scRf N) ^ 2 * M e) + likelihoodScale N) := by
      calc (N : ℝ≥0∞) ^ (n + 2) * (ENNReal.ofReal (C₀ * (z / scRf N) ^ 2) * q)
          = ENNReal.ofReal (C₀ * (z / scRf N) ^ 2) * ((N : ℝ≥0∞) ^ (n + 2) * q) := by ring
        _ ≤ ENNReal.ofReal (C₀ * (z / scRf N) ^ 2) * ENNReal.ofReal (M e) :=
          by gcongr
        _ = ENNReal.ofReal (C₀ * ((z / scRf N) ^ 2 * M e)) := by
          rw [← ENNReal.ofReal_mul (mul_nonneg hC₀.le (sq_nonneg _)), mul_assoc]
        _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
    have hst := sts_tail (k := ⌈A * likelihoodScale N⌉₊) μ (W e z)
      (ENNReal.ofReal (C₀ * (z / scRf N) ^ 2) * q) (C₀ * ((z / scRf N) ^ 2 * M e) + likelihoodScale N) (D : ℝ)
      (by linarith [mul_nonneg hC₀.le hx0]) (Nat.cast_nonneg D) hmean
      (fun M' hM' => hfix' (Q e) (Q' e) (hQ e).1 (hQ e).2.1 z hzI M' hM')
    have hle : Real.exp (-((⌈A * likelihoodScale N⌉₊ : ℕ) : ℝ)) ≤ Real.exp (-(A * likelihoodScale N)) := by
      apply Real.exp_le_exp.2
      have := Nat.le_ceil (A * likelihoodScale N)
      linarith
    exact hst.trans (ENNReal.ofReal_le_ofReal hle)
  -- the union over classes, shells and degrees `D ∈ range (N^(n+2)+1)`
  let B : Set (arr_hat_Space N) := ⋃ e ∈ (Finset.univ : Finset ι), ⋃ z ∈ shells F.E N,
    ⋃ D ∈ Finset.range (N ^ (n + 2) + 1), Bad e z
      (C₀ * ((z / scRf N) ^ 2 * M e) + likelihoodScale N) ⌈A * likelihoodScale N⌉₊ (D : ℝ)
  have hBle : μ B ≤ ENNReal.ofReal (∑ e ∈ (Finset.univ : Finset ι),
      ∑ z ∈ shells F.E N, ∑ D ∈ Finset.range (N ^ (n + 2) + 1), Real.exp (-(A * likelihoodScale N))) := by
    refine (measure_biUnion_finset_le _ _).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun e _ => Finset.sum_nonneg fun z _ =>
      Finset.sum_nonneg fun D _ => (Real.exp_pos _).le)]
    refine Finset.sum_le_sum fun e _ => ?_
    refine (measure_biUnion_finset_le _ _).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun z _ => Finset.sum_nonneg fun D _ => (Real.exp_pos _).le)]
    refine Finset.sum_le_sum fun z hz => ?_
    refine (measure_biUnion_finset_le _ _).trans ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun D _ => (Real.exp_pos _).le)]
    exact Finset.sum_le_sum fun D _ => hbad_le e z hz D
  have hsum_real : ∑ e ∈ (Finset.univ : Finset ι), ∑ z ∈ shells F.E N, ∑ D ∈ Finset.range (N ^ (n + 2) + 1),
      Real.exp (-(A * likelihoodScale N))
      = (Fintype.card ι : ℝ) * (((shells F.E N).card : ℝ) * (((N : ℝ) ^ (n + 2) + 1) * Real.exp (-(A * likelihoodScale N)))) := by
    simp only [Finset.sum_const, Finset.card_univ, Finset.card_range, nsmul_eq_mul]
    push_cast; ring
  -- the arithmetic of the union bound
  have eN : ∀ m : ℕ, (N : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log N) := fun m => by
    rw [Real.exp_natCast_mul, Real.exp_log hNpos]
  have hcard_ι : (Fintype.card ι : ℝ) ≤ Real.exp ((q₀ : ℝ) * (10 * likelihoodScale N)) := by
    refine hι.trans ?_
    rw [eN q₀]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hlogp hq0)
  have hcard_sh : ((shells F.E N).card : ℝ) ≤ Real.exp (17 * likelihoodScale N) := by
    have := tut_shells_card_le F.E N hN1 hS.env.beta
    linarith [Real.add_one_le_exp (17 * likelihoodScale N)]
  have hrange : (N : ℝ) ^ (n + 2) + 1 ≤ Real.exp (likelihoodScale N) *
      Real.exp (((n : ℝ) + 2) * (10 * likelihoodScale N)) := by
    have h1 : (N : ℝ) ^ (n + 2) ≤ Real.exp (((n : ℝ) + 2) * (10 * likelihoodScale N)) := by
      rw [eN]
      apply Real.exp_le_exp.2
      push_cast
      exact mul_le_mul_of_nonneg_left hlogp (by positivity)
    have h2 : (1 : ℝ) ≤ (N : ℝ) ^ (n + 2) := one_le_pow₀ (by exact_mod_cast hN1)
    have h3 : (2 : ℝ) ≤ Real.exp (likelihoodScale N) := by
      linarith [Real.add_one_le_exp (likelihoodScale N)]
    have h4 : 2 * Real.exp (((n : ℝ) + 2) * (10 * likelihoodScale N)) ≤
        Real.exp (likelihoodScale N) * Real.exp (((n : ℝ) + 2) * (10 * likelihoodScale N)) :=
      mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
    have h5 : (1 : ℝ) ≤ Real.exp (((n : ℝ) + 2) * (10 * likelihoodScale N)) := by linarith
    linarith
  have hfin : (Fintype.card ι : ℝ) * (((shells F.E N).card : ℝ) *
      (((N : ℝ) ^ (n + 2) + 1) * Real.exp (-(A * likelihoodScale N)))) ≤ Real.exp (-(2*(a+1) * likelihoodScale N)) := by
    calc (Fintype.card ι : ℝ) * (((shells F.E N).card : ℝ) *
          (((N : ℝ) ^ (n + 2) + 1) * Real.exp (-(A * likelihoodScale N))))
        ≤ Real.exp ((q₀ : ℝ) * (10 * likelihoodScale N)) * (Real.exp (17 * likelihoodScale N) *
          (Real.exp (likelihoodScale N) * Real.exp (((n : ℝ) + 2) * (10 * likelihoodScale N)) *
            Real.exp (-(A * likelihoodScale N)))) := by
          gcongr
      _ = Real.exp (-(2*(a+1) * likelihoodScale N)) := by
          simp only [← Real.exp_add]
          congr 1
          rw [hAdef]; ring
  have hBfin : μ B ≤ ENNReal.ofReal (Real.exp (-(2*(a+1) * likelihoodScale N))) := by
    refine hBle.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hsum_real]
    exact hfin
  obtain ⟨hhat,hprob,_⟩ := hden F N L.I.a (by omega) hS
  have hoff := cur_offgood_of_joint L.I.a (a+1) P hP Bs T pad Cf cf hS hhat hprob
    (toMeasurable μ B) (measurableSet_toMeasurable _ _)
    (fun Zh ξ => (Zh,ξ) ∉ toMeasurable μ B) (fun _ _ h => h) (by
      rw [measure_toMeasurable]
      exact by simpa only [neg_mul] using hBfin)
  refine arr_hat_mono (arr_hat_inter hp1 hoff (hguard F N L (by omega) hS hout)) ?_
  intro Zh ξ H
  obtain ⟨O,hO,hξ,hgz⟩ := H.2
  have hlog := (tasm_logScale N (by omega)).1
  refine ⟨O,hO.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hexp1.le hC₀.le]) (pow_nonneg (zero_le_one.trans hlog) _)) hp0),?_⟩
  intro e z hz 𝒮 hcl D hD
  let Z : arr_hat_Space N := (Zh,ξ)
  have hzI := tut_shell_mem F.E N z hz hερ
  have hWt (τ) (hτ : τ ∈ 𝒮) : Function.Injective τ ∧ Z ∈ W e z τ := by
    obtain ⟨hinj,hkeep,hfine,hQτ⟩ := hcl τ hτ
    have hh := hgz z hzI.2 (τ 0) (hkeep 0) (τ 1) (hkeep 1) hfine
    exact ⟨hinj,hξ,hh.1,hh.2,hQτ⟩
  have hZ := H.1
  have hZB : Z ∉ B := fun h => hZ (subset_toMeasurable _ _ h)
  have hz0 : 0 ≤ (z / scRf N) ^ 2 * M e := mul_nonneg (sq_nonneg _) (hQ e).2.2.1
  have hmD : min D (N ^ (n + 2)) ∈ Finset.range (N ^ (n + 2) + 1) :=
    Finset.mem_range.2 (Nat.lt_succ_of_le (min_le_right _ _))
  have hZb : Z ∉ Bad e z (C₀ * ((z / scRf N) ^ 2 * M e) + likelihoodScale N)
      ⌈A * likelihoodScale N⌉₊ ((min D (N ^ (n + 2)) : ℕ) : ℝ) := fun h =>
    hZB (Set.mem_iUnion₂.2 ⟨e, Finset.mem_univ e, Set.mem_iUnion₂.2 ⟨z, hz, Set.mem_iUnion₂.2 ⟨_, hmD, h⟩⟩⟩)
  by_contra hlt
  have hlt' := not_le.1 hlt
  apply hZb
  simp only [Bad, Set.mem_ofPred_eq]
  refine ⟨𝒮, hWt, fun τ hτ => ?_, ?_⟩
  · have hle : (𝒮.filter fun σ => ∃ a b, σ a = τ b).card ≤ min D (N ^ (n + 2)) :=
      Nat.le_min.2 ⟨hD τ hτ, (Finset.card_le_univ _).trans hcardU.le⟩
    exact_mod_cast hle
  · have hk1 : ((⌈A * likelihoodScale N⌉₊ : ℕ) : ℝ) ≤ (A + 1) * likelihoodScale N := by
      have h1 := Nat.ceil_lt_add_one (mul_nonneg hApos.le hp0)
      nlinarith [hp1]
    have hDr : ((min D (N ^ (n + 2)) : ℕ) : ℝ) ≤ (D : ℝ) + 1 := by
      have : min D (N ^ (n + 2)) ≤ D + 1 := le_trans (min_le_left _ _) (Nat.le_succ D)
      exact_mod_cast this
    have hkD : ((⌈A * likelihoodScale N⌉₊ : ℕ) : ℝ) * ((min D (N ^ (n + 2)) : ℕ) : ℝ) ≤
        (A + 1) * likelihoodScale N * ((D : ℝ) + 1) :=
      mul_le_mul hk1 hDr (Nat.cast_nonneg _) (by positivity)
    have t1 : 0 ≤ Real.exp 1 * ((z / scRf N) ^ 2 * M e) := mul_nonneg hexp1.le hz0
    have t2 : 0 ≤ Real.exp 1 * C₀ * likelihoodScale N * ((D : ℝ) + 1) := by positivity
    have t3 : 0 ≤ Real.exp 1 * likelihoodScale N * (D : ℝ) := by positivity
    have t4 : 0 ≤ (A + 1) * ((z / scRf N) ^ 2 * M e) := mul_nonneg (by linarith) hz0
    have harith : Real.exp 1 * (C₀ * ((z / scRf N) ^ 2 * M e) + likelihoodScale N)
        + ((⌈A * likelihoodScale N⌉₊ : ℕ) : ℝ) * ((min D (N ^ (n + 2)) : ℕ) : ℝ)
        ≤ (Cg + Real.exp 1 * C₀ + Real.exp 1 + A + 1) * ((z / scRf N) ^ 2 * M e + likelihoodScale N * ((D : ℝ) + 1)) := by
      have t5 : 0 ≤ Cg * ((z / scRf N) ^ 2 * M e + likelihoodScale N * ((D : ℝ) + 1)) := by positivity
      nlinarith [hkD, t1, t2, t3, t4, t5, hexp1]
    exact harith.trans hlt'.le

end ChaosF.Proofs
