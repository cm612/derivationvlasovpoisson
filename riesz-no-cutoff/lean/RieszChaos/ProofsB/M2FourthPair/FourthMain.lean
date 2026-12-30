module

public import RieszChaos.ProofsB.M2FourthPair.FourthMoment

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Finset Filter Topology
open scoped BigOperators ENNReal

namespace RieszChaos.ProofsB.M2PairFourth

open RieszChaos

set_option maxHeartbeats 790000 in
/-- Fourth-moment bound for the pair average of a bounded measurable separately
centred kernel.  The two terms are the row-`L²` square integral
`J = ∫ (∫ H²)²` and the Hilbert–Schmidt square `K = ∫∫ H²`, with the
`N^{-1/2}` coefficient. -/
theorem pairKernelAverage_fourth_le
    {μ : Measure Phase} [IsProbabilityMeasure μ]
    {H : Phase → Phase → ℝ}
    (hHm : Measurable (Function.uncurry H))
    (hHcent : IsSeparatelyCentred μ H)
    {L : ℝ} (hL0 : 0 ≤ L) (hHb : ∀ z z', |H z z'| ≤ L) :
    ∀ N : ℕ, 1 ≤ N →
      ∫ Z : Config N, (pairKernelAverage H Z) ^ 4
          ∂(Measure.pi fun _ : Fin N => μ)
        ≤ 100 * (∫ x : Phase, (∫ y : Phase, (H x y) ^ 2 ∂μ) ^ 2 ∂μ)
          + 100 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * L ^ 2 * kernelHSSq μ H := by
  have hK_nonneg : 0 ≤ kernelHSSq μ H := by
    unfold kernelHSSq
    exact integral_nonneg fun x => integral_nonneg fun y => sq_nonneg _
  have hJ_nonneg : 0 ≤ ∫ x : Phase, (∫ y : Phase, (H x y) ^ 2 ∂μ) ^ 2 ∂μ :=
    integral_nonneg fun x => sq_nonneg _
  intro N hN
  induction N, hN using Nat.le_induction with
  | base =>
      have hint_zero : ∫ Z : Config 1, (pairKernelAverage H Z) ^ 4
          ∂(Measure.pi fun _ : Fin 1 => μ) = 0 := by
        simp
      rw [hint_zero]
      have h1 : ((1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) = 1 := by
        norm_num
      rw [h1]
      nlinarith [hJ_nonneg, hK_nonneg, sq_nonneg L]
  | succ N hN ih =>
      have hNpos : 0 < N := by omega
      haveI hprobN : IsProbabilityMeasure (Measure.pi fun _ : Fin N => μ) :=
        Measure.pi.instIsProbabilityMeasure _
      let νN : Measure (Fin N → Phase) := Measure.pi fun _ : Fin N => μ
      let νP : Measure (Phase × (Fin N → Phase)) := μ.prod νN
      let B : (Fin N → Phase) → ℝ := fun rest => pairKernelAverage H rest
      let S : Phase × (Fin N → Phase) → ℝ := fun p => ∑ i : Fin N, H p.1 (p.2 i)
      let a : ℝ := (N : ℝ) / ((N : ℝ) + 1)
      let c : ℝ := 1 / ((N : ℝ) + 1)
      have hN1pos : (0 : ℝ) < (N : ℝ) + 1 := by
        have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
        linarith
      have ha0 : 0 ≤ a := by dsimp [a]; positivity
      have hc0 : 0 ≤ c := by dsimp [c]; positivity
      have hcpos : 0 < c := by dsimp [c]; positivity
      have hac : a + c = 1 := by
        dsimp [a, c]
        field_simp
      have ha_le1 : a ≤ 1 := by linarith [hc0, hac]
      have hc_le1 : c ≤ 1 := by
        dsimp [c]
        rw [div_le_one hN1pos]
        have : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
        linarith
      let E : ℝ := ∫ rest : Fin N → Phase, (B rest) ^ 4 ∂νN
      let G : ℝ := ∫ p : Phase × (Fin N → Phase), (S p) ^ 4 ∂νP
      let M : ℝ := (N : ℝ) * L
      have hM0 : 0 ≤ M := mul_nonneg (Nat.cast_nonneg N) hL0
      -- measurability and bounds
      have hBm : Measurable B := measurable_pairKernelAverage hHm
      have hBb : ∀ rest : Fin N → Phase, |B rest| ≤ M := by
        intro rest
        exact pairKernelAverage_abs_le hHb rest
      have hSm : Measurable S := by
        refine Finset.measurable_sum _ (fun i _ => ?_)
        exact hHm.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
      have hSb : ∀ p : Phase × (Fin N → Phase), |S p| ≤ M := by
        intro p
        calc |S p| = |∑ i : Fin N, H p.1 (p.2 i)| := rfl
          _ ≤ ∑ i : Fin N, |H p.1 (p.2 i)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _i : Fin N, L := Finset.sum_le_sum (fun i _ => hHb _ _)
          _ = M := by dsimp [M]; simp
      -- integrability of monomials on the product
      have hint_pow : ∀ (k l : ℕ), Integrable
          (fun p : Phase × (Fin N → Phase) => (B p.2) ^ k * (S p) ^ l) νP := by
        intro k l
        refine integrable_of_bounded_prob (C := M ^ (k + l)) ?_ (by positivity) (fun p => ?_)
        · exact ((hBm.comp measurable_snd).pow_const k).mul (hSm.pow_const l)
        · rw [abs_mul, abs_pow, abs_pow]
          have h1 : |B p.2| ^ k ≤ M ^ k :=
            pow_le_pow_left₀ (abs_nonneg _) (hBb p.2) k
          have h2 : |S p| ^ l ≤ M ^ l :=
            pow_le_pow_left₀ (abs_nonneg _) (hSb p) l
          calc |B p.2| ^ k * |S p| ^ l ≤ M ^ k * M ^ l :=
                mul_le_mul h1 h2 (pow_nonneg (abs_nonneg _) l) (pow_nonneg hM0 k)
            _ = M ^ (k + l) := by rw [pow_add]
      have hB4p : Integrable (fun p : Phase × (Fin N → Phase) => (B p.2) ^ 4) νP := by
        simpa using hint_pow 4 0
      have hS4p : Integrable (fun p : Phase × (Fin N → Phase) => (S p) ^ 4) νP := by
        simpa using hint_pow 0 4
      have hB2S2 : Integrable (fun p : Phase × (Fin N → Phase) => (B p.2) ^ 2 * (S p) ^ 2) νP :=
        hint_pow 2 2
      have hB3S : Integrable (fun p : Phase × (Fin N → Phase) => (B p.2) ^ 3 * S p) νP := by
        simpa using hint_pow 3 1
      have hBS3 : Integrable (fun p : Phase × (Fin N → Phase) => B p.2 * (S p) ^ 3) νP := by
        simpa using hint_pow 1 3
      -- peeled integral and expansion
      have hN1eq : ((N + 1 : ℕ) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
      have hg : Integrable (fun Z : Config (N + 1) => (pairKernelAverage H Z) ^ 4)
          (Measure.pi fun _ : Fin (N + 1) => μ) := by
        haveI hprob1 : IsProbabilityMeasure (Measure.pi fun _ : Fin (N + 1) => μ) :=
          Measure.pi.instIsProbabilityMeasure _
        refine integrable_of_bounded_prob (C := (((N + 1 : ℕ) : ℝ) * L) ^ 4)
          ((measurable_pairKernelAverage hHm).pow_const 4) (by positivity) (fun Z => ?_)
        rw [abs_pow]
        have hb := pairKernelAverage_abs_le (N := N + 1) (P := H) (C := L) hHb Z
        exact pow_le_pow_left₀ (abs_nonneg _) hb 4
      have hcons_eq : ∀ p : Phase × (Fin N → Phase),
          pairKernelAverage H (Fin.cons (α := fun _ : Fin (N + 1) => Phase) p.1 p.2) =
            a * B p.2 + c * S p := by
        intro p
        rw [pairKernelAverage_cons_eq H]
      have hpeel : ∫ Z : Config (N + 1), (pairKernelAverage H Z) ^ 4
            ∂(Measure.pi fun _ : Fin (N + 1) => μ)
          = ∫ p : Phase × (Fin N → Phase), (a * B p.2 + c * S p) ^ 4 ∂νP := by
        rw [peel_integral N (fun Z : Config (N + 1) => (pairKernelAverage H Z) ^ 4) hg]
        apply integral_congr_ae
        filter_upwards with p
        rw [hcons_eq p]
      -- expand the fourth power and integrate term by term
      let F0 : Phase × (Fin N → Phase) → ℝ := fun p => a ^ 4 * (B p.2) ^ 4
      let F1 : Phase × (Fin N → Phase) → ℝ := fun p => 4 * a ^ 3 * c * ((B p.2) ^ 3 * S p)
      let F2 : Phase × (Fin N → Phase) → ℝ := fun p => 6 * a ^ 2 * c ^ 2 * ((B p.2) ^ 2 * (S p) ^ 2)
      let F3 : Phase × (Fin N → Phase) → ℝ := fun p => 4 * a * c ^ 3 * (B p.2 * (S p) ^ 3)
      let F4 : Phase × (Fin N → Phase) → ℝ := fun p => c ^ 4 * (S p) ^ 4
      have hF0i : Integrable F0 νP := hB4p.const_mul (a ^ 4)
      have hF1i : Integrable F1 νP := hB3S.const_mul (4 * a ^ 3 * c)
      have hF2i : Integrable F2 νP := hB2S2.const_mul (6 * a ^ 2 * c ^ 2)
      have hF3i : Integrable F3 νP := hBS3.const_mul (4 * a * c ^ 3)
      have hF4i : Integrable F4 νP := hS4p.const_mul (c ^ 4)
      have hExp_fun : (fun p : Phase × (Fin N → Phase) => (a * B p.2 + c * S p) ^ 4) =
          fun p => F0 p + F1 p + F2 p + F3 p + F4 p := by
        funext p
        dsimp [F0, F1, F2, F3, F4]
        ring
      have hExp_int : ∫ p : Phase × (Fin N → Phase), (a * B p.2 + c * S p) ^ 4 ∂νP =
          a ^ 4 * E + 4 * a ^ 3 * c * (∫ p, (B p.2) ^ 3 * S p ∂νP) +
            6 * a ^ 2 * c ^ 2 * (∫ p, (B p.2) ^ 2 * (S p) ^ 2 ∂νP) +
            4 * a * c ^ 3 * (∫ p, B p.2 * (S p) ^ 3 ∂νP) + c ^ 4 * G := by
        rw [hExp_fun]
        have hadd34 : (∫ p : Phase × (Fin N → Phase), F0 p + F1 p + F2 p + F3 p + F4 p ∂νP)
            = (∫ p, F0 p + F1 p + F2 p + F3 p ∂νP) + ∫ p, F4 p ∂νP :=
          integral_add (f := fun p => F0 p + F1 p + F2 p + F3 p) (g := F4)
            (((hF0i.add hF1i).add hF2i).add hF3i) hF4i
        have hadd23 : (∫ p : Phase × (Fin N → Phase), F0 p + F1 p + F2 p + F3 p ∂νP)
            = (∫ p, F0 p + F1 p + F2 p ∂νP) + ∫ p, F3 p ∂νP :=
          integral_add (f := fun p => F0 p + F1 p + F2 p) (g := F3)
            ((hF0i.add hF1i).add hF2i) hF3i
        have hadd12 : (∫ p : Phase × (Fin N → Phase), F0 p + F1 p + F2 p ∂νP)
            = (∫ p, F0 p + F1 p ∂νP) + ∫ p, F2 p ∂νP :=
          integral_add (f := fun p => F0 p + F1 p) (g := F2)
            (hF0i.add hF1i) hF2i
        have hadd01 : (∫ p : Phase × (Fin N → Phase), F0 p + F1 p ∂νP)
            = (∫ p, F0 p ∂νP) + ∫ p, F1 p ∂νP :=
          integral_add (f := F0) (g := F1) hF0i hF1i
        rw [hadd34, hadd23, hadd12, hadd01]
        have hF0val : ∫ p : Phase × (Fin N → Phase), F0 p ∂νP = a ^ 4 * E := by
          dsimp [F0]
          rw [integral_const_mul]
          congr 1
          have h := integral_fun_snd (μ := μ) (ν := νN)
            (f := fun rest : Fin N → Phase => (B rest) ^ 4)
          simpa [νP, E, νN] using h
        have hF4val : ∫ p : Phase × (Fin N → Phase), F4 p ∂νP = c ^ 4 * G := by
          dsimp [F4, G]
          rw [integral_const_mul]
        have hF1val : ∫ p : Phase × (Fin N → Phase), F1 p ∂νP =
            4 * a ^ 3 * c * (∫ p, (B p.2) ^ 3 * S p ∂νP) := by
          dsimp [F1]; rw [integral_const_mul]
        have hF2val : ∫ p : Phase × (Fin N → Phase), F2 p ∂νP =
            6 * a ^ 2 * c ^ 2 * (∫ p, (B p.2) ^ 2 * (S p) ^ 2 ∂νP) := by
          dsimp [F2]; rw [integral_const_mul]
        have hF3val : ∫ p : Phase × (Fin N → Phase), F3 p ∂νP =
            4 * a * c ^ 3 * (∫ p, B p.2 * (S p) ^ 3 ∂νP) := by
          dsimp [F3]; rw [integral_const_mul]
        rw [hF0val, hF1val, hF2val, hF3val, hF4val]
      -- the cross term with three `S` factors evaluated using integration in `x`
      have hSslice_zero : ∀ rest : Fin N → Phase, ∫ x : Phase, S (x, rest) ∂μ = 0 := by
        intro rest
        simp only [S]
        rw [integral_finsetSum]
        · apply Finset.sum_eq_zero
          intro i _
          exact hHcent.2 (rest i)
        · intro i _
          refine integrable_of_bounded_prob (C := L) ?_ hL0 (fun x => hHb x (rest i))
          have hcomp := hHm.comp (measurable_id.prodMk
            ((measurable_const : Measurable fun _ : Phase => rest i)))
          simpa [Function.uncurry, Function.comp_def] using hcomp
      have hA1_zero : ∫ p : Phase × (Fin N → Phase), (B p.2) ^ 3 * S p ∂νP = 0 := by
        rw [integral_prod_symm _ hB3S]
        have hinner : ∀ rest : Fin N → Phase,
            ∫ x : Phase, (B rest) ^ 3 * S (x, rest) ∂μ = 0 := by
          intro rest
          rw [integral_const_mul, hSslice_zero rest, mul_zero]
        simp_rw [hinner]
        simp
      have hB4p_eq_E : ∫ p : Phase × (Fin N → Phase), (B p.2) ^ 4 ∂νP = E := by
        have h := integral_fun_snd (μ := μ) (ν := νN)
          (f := fun rest : Fin N → Phase => (B rest) ^ 4)
        simpa [νP, E, νN] using h
      -- Cauchy–Schwarz for the `B²S²` term
      have hA2_bound : ∫ p : Phase × (Fin N → Phase), (B p.2) ^ 2 * (S p) ^ 2 ∂νP
          ≤ Real.sqrt E * Real.sqrt G := by
        have hfm : AEMeasurable (fun p : Phase × (Fin N → Phase) => (B p.2) ^ 2) νP :=
          (hBm.comp measurable_snd).pow_const 2 |>.aemeasurable
        have hgm : AEMeasurable (fun p : Phase × (Fin N → Phase) => (S p) ^ 2) νP :=
          (hSm.pow_const 2).aemeasurable
        have hf2 : Integrable (fun p : Phase × (Fin N → Phase) => ((B p.2) ^ 2) ^ 2) νP := by
          refine hB4p.congr (Filter.Eventually.of_forall fun p => ?_)
          ring
        have hg2 : Integrable (fun p : Phase × (Fin N → Phase) => ((S p) ^ 2) ^ 2) νP := by
          refine hS4p.congr (Filter.Eventually.of_forall fun p => ?_)
          ring
        have hcs := RieszChaos.ProofsB.E4Inc.real_abs_integral_mul_le_gen (μ := νP)
          (f := fun p : Phase × (Fin N → Phase) => (B p.2) ^ 2)
          (g := fun p : Phase × (Fin N → Phase) => (S p) ^ 2) hfm hgm hf2 hg2
        have hnonneg : 0 ≤ ∫ p : Phase × (Fin N → Phase),
            (B p.2) ^ 2 * (S p) ^ 2 ∂νP :=
          integral_nonneg fun p => mul_nonneg (sq_nonneg _) (sq_nonneg _)
        have heqabs : ∫ p : Phase × (Fin N → Phase), (B p.2) ^ 2 * (S p) ^ 2 ∂νP =
            |∫ p : Phase × (Fin N → Phase), (B p.2) ^ 2 * (S p) ^ 2 ∂νP| :=
          (abs_of_nonneg hnonneg).symm
        have hf2eq : ∫ p : Phase × (Fin N → Phase), ((B p.2) ^ 2) ^ 2 ∂νP =
            ∫ p : Phase × (Fin N → Phase), (B p.2) ^ 4 ∂νP := by
          apply integral_congr_ae; filter_upwards with p; ring
        have hg2eq : ∫ p : Phase × (Fin N → Phase), ((S p) ^ 2) ^ 2 ∂νP =
            ∫ p : Phase × (Fin N → Phase), (S p) ^ 4 ∂νP := by
          apply integral_congr_ae; filter_upwards with p; ring
        rw [← heqabs, hf2eq, hg2eq, hB4p_eq_E] at hcs
        have hGeq : ∫ p : Phase × (Fin N → Phase), (S p) ^ 4 ∂νP = G := rfl
        rw [hGeq] at hcs
        exact hcs
      -- Hölder 4 / (4/3) for the `B S³` term
      have hA3_bound : ∫ p : Phase × (Fin N → Phase), B p.2 * (S p) ^ 3 ∂νP
          ≤ E ^ (1 / 4 : ℝ) * G ^ (3 / 4 : ℝ) := by
        have hfm : AEMeasurable (fun p : Phase × (Fin N → Phase) => B p.2) νP :=
          (hBm.comp measurable_snd).aemeasurable
        have hgm : AEMeasurable (fun p : Phase × (Fin N → Phase) => S p) νP :=
          hSm.aemeasurable
        have hhint : Integrable (fun p : Phase × (Fin N → Phase) => |B p.2| * |S p| ^ 3) νP := by
          have hm : Measurable (fun p : Phase × (Fin N → Phase) => |B p.2| * |S p| ^ 3) :=
            ((hBm.comp measurable_snd).abs).mul ((hSm.abs).pow_const 3)
          refine integrable_of_bounded_prob (C := M ^ 4) hm (by positivity) (fun p => ?_)
          rw [abs_of_nonneg (mul_nonneg (abs_nonneg _) (pow_nonneg (abs_nonneg _) 3))]
          calc |B p.2| * |S p| ^ 3 ≤ M * M ^ 3 := by
                refine mul_le_mul (hBb p.2) (pow_le_pow_left₀ (abs_nonneg _) (hSb p) 3)
                  (pow_nonneg (abs_nonneg _) 3) hM0
            _ = M ^ 4 := by ring
        have hH := integral_abs_mul_cube_le (ν := νP)
          (f := fun p : Phase × (Fin N → Phase) => B p.2)
          (g := fun p : Phase × (Fin N → Phase) => S p)
          hfm hgm hB4p hS4p hhint
        have h_abs_eq : ∫ p : Phase × (Fin N → Phase), |B p.2| * |S p| ^ 3 ∂νP =
            ∫ p : Phase × (Fin N → Phase), |B p.2 * (S p) ^ 3| ∂νP := by
          apply integral_congr_ae; filter_upwards with p
          rw [abs_mul, abs_pow]
        have h_le_abs : ∫ p : Phase × (Fin N → Phase), B p.2 * (S p) ^ 3 ∂νP ≤
            |∫ p : Phase × (Fin N → Phase), B p.2 * (S p) ^ 3 ∂νP| := le_abs_self _
        have h_abs_int : |∫ p : Phase × (Fin N → Phase), B p.2 * (S p) ^ 3 ∂νP|
            ≤ ∫ p : Phase × (Fin N → Phase), |B p.2 * (S p) ^ 3| ∂νP :=
          abs_integral_le_integral_abs
        calc ∫ p : Phase × (Fin N → Phase), B p.2 * (S p) ^ 3 ∂νP
            ≤ |∫ p : Phase × (Fin N → Phase), B p.2 * (S p) ^ 3 ∂νP| := h_le_abs
          _ ≤ ∫ p : Phase × (Fin N → Phase), |B p.2 * (S p) ^ 3| ∂νP := h_abs_int
          _ = ∫ p : Phase × (Fin N → Phase), |B p.2| * |S p| ^ 3 ∂νP := h_abs_eq.symm
          _ ≤ (∫ p : Phase × (Fin N → Phase), (B p.2) ^ 4 ∂νP) ^ (1 / 4 : ℝ) *
                (∫ p : Phase × (Fin N → Phase), (S p) ^ 4 ∂νP) ^ (3 / 4 : ℝ) := hH
          _ = E ^ (1 / 4 : ℝ) * G ^ (3 / 4 : ℝ) := by
              rw [hB4p_eq_E]
      have hG_bound : G ≤ (N : ℝ) * L ^ 2 * kernelHSSq μ H +
          3 * (N : ℝ) ^ 2 * ∫ x : Phase, (∫ y : Phase, (H x y) ^ 2 ∂μ) ^ 2 ∂μ := by
        have h := integral_sum_pow_four_le (μ := μ) hHm hHcent hL0 hHb N
        simpa [G, S, νP, νN] using h
      have hE_nonneg : 0 ≤ E := integral_nonneg fun rest => by positivity
      have hG_nonneg : 0 ≤ G := integral_nonneg fun p => by positivity
      -- algebraic coefficients in the induction step
      have hcoef_id : a ^ 4 + 3 * a ^ 2 * c + a * c ^ 3 = a := by
        dsimp [a, c]
        field_simp
        ring
      have hGcoef_bound : 3 * a ^ 2 * c ^ 3 + 3 * a * c ^ 3 + c ^ 4 ≤ 6 * c ^ 3 := by
        have hinner : 3 * a ^ 2 + 3 * a + c ≤ 6 := by
          have ha_eq : a = 1 - c := by linarith
          nlinarith [ha_eq, hc0, hc_le1]
        have hc3 : 0 ≤ c ^ 3 := by positivity
        have hmul := mul_le_mul_of_nonneg_right hinner hc3
        nlinarith [hmul]
      -- Young inequalities
      have hYoung2 : 6 * a ^ 2 * c ^ 2 * (Real.sqrt E * Real.sqrt G) ≤
          3 * a ^ 2 * c * E + 3 * a ^ 2 * c ^ 3 * G := by
        have hY := young_sqrt_le (E := E) (G := G) (c := c) hE_nonneg hG_nonneg hcpos
        have hcoefnn : 0 ≤ 6 * a ^ 2 * c ^ 2 := by positivity
        have h1 := mul_le_mul_of_nonneg_left hY hcoefnn
        calc 6 * a ^ 2 * c ^ 2 * (Real.sqrt E * Real.sqrt G)
            ≤ 6 * a ^ 2 * c ^ 2 * (E / (2 * c) + c * G / 2) := h1
          _ = 3 * a ^ 2 * c * E + 3 * a ^ 2 * c ^ 3 * G := by
              field_simp [hcpos.ne']
              ring
      have hYoung4 : 4 * a * c ^ 3 * (E ^ (1 / 4 : ℝ) * G ^ (3 / 4 : ℝ)) ≤
          a * c ^ 3 * E + 3 * a * c ^ 3 * G := by
        have hY := young_quarter_le (E := E) (G := G) hE_nonneg hG_nonneg
        have hcoefnn : 0 ≤ 4 * a * c ^ 3 := by positivity
        have h1 := mul_le_mul_of_nonneg_left hY hcoefnn
        calc 4 * a * c ^ 3 * (E ^ (1 / 4 : ℝ) * G ^ (3 / 4 : ℝ))
            ≤ 4 * a * c ^ 3 * ((E + 3 * G) / 4) := h1
          _ = a * c ^ 3 * E + 3 * a * c ^ 3 * G := by ring
      -- assemble
      have hmain_step : ∫ Z : Config (N + 1), (pairKernelAverage H Z) ^ 4
            ∂(Measure.pi fun _ : Fin (N + 1) => μ)
          ≤ a * E + 6 * c ^ 3 * G := by
        rw [hpeel, hExp_int]
        have hA1_zero' := hA1_zero
        rw [hA1_zero']
        have hA2_mul : 6 * a ^ 2 * c ^ 2 * (∫ p : Phase × (Fin N → Phase),
            (B p.2) ^ 2 * (S p) ^ 2 ∂νP) ≤ 6 * a ^ 2 * c ^ 2 * (Real.sqrt E * Real.sqrt G) := by
          exact mul_le_mul_of_nonneg_left hA2_bound (by positivity)
        have hA3_mul : 4 * a * c ^ 3 * (∫ p : Phase × (Fin N → Phase),
            B p.2 * (S p) ^ 3 ∂νP) ≤ 4 * a * c ^ 3 * (E ^ (1 / 4 : ℝ) * G ^ (3 / 4 : ℝ)) := by
          exact mul_le_mul_of_nonneg_left hA3_bound (by positivity)
        have hstep1 : a ^ 4 * E + 4 * a ^ 3 * c * 0 +
            6 * a ^ 2 * c ^ 2 * (∫ p : Phase × (Fin N → Phase), (B p.2) ^ 2 * (S p) ^ 2 ∂νP) +
            4 * a * c ^ 3 * (∫ p : Phase × (Fin N → Phase), B p.2 * (S p) ^ 3 ∂νP) + c ^ 4 * G
            ≤ a ^ 4 * E + 4 * a ^ 3 * c * 0 +
              6 * a ^ 2 * c ^ 2 * (Real.sqrt E * Real.sqrt G) +
              4 * a * c ^ 3 * (E ^ (1 / 4 : ℝ) * G ^ (3 / 4 : ℝ)) + c ^ 4 * G := by
          nlinarith [hA2_mul, hA3_mul]
        have hstep2 : a ^ 4 * E + 4 * a ^ 3 * c * 0 +
              6 * a ^ 2 * c ^ 2 * (Real.sqrt E * Real.sqrt G) +
              4 * a * c ^ 3 * (E ^ (1 / 4 : ℝ) * G ^ (3 / 4 : ℝ)) + c ^ 4 * G
            ≤ a ^ 4 * E + 4 * a ^ 3 * c * 0 +
              (3 * a ^ 2 * c * E + 3 * a ^ 2 * c ^ 3 * G) +
              (a * c ^ 3 * E + 3 * a * c ^ 3 * G) + c ^ 4 * G := by
          nlinarith [hYoung2, hYoung4]
        have hstep3 : a ^ 4 * E + 4 * a ^ 3 * c * 0 +
              (3 * a ^ 2 * c * E + 3 * a ^ 2 * c ^ 3 * G) +
              (a * c ^ 3 * E + 3 * a * c ^ 3 * G) + c ^ 4 * G
            = (a ^ 4 + 3 * a ^ 2 * c + a * c ^ 3) * E +
              (3 * a ^ 2 * c ^ 3 + 3 * a * c ^ 3 + c ^ 4) * G := by ring
        have hstep4 : (3 * a ^ 2 * c ^ 3 + 3 * a * c ^ 3 + c ^ 4) * G ≤ 6 * c ^ 3 * G :=
          mul_le_mul_of_nonneg_right hGcoef_bound hG_nonneg
        rw [hstep3, hcoef_id] at hstep2
        exact le_trans hstep1 (le_trans hstep2 (by nlinarith [hstep4]))
      -- substitute the induction hypothesis and the `G` bound
      have hE_bound := ih
      have hcombine : a * E + 6 * c ^ 3 * G
          ≤ (a * 100 + 18 * c ^ 3 * (N : ℝ) ^ 2) *
              ∫ x : Phase, (∫ y : Phase, (H x y) ^ 2 ∂μ) ^ 2 ∂μ +
            (a * 100 * (N : ℝ) ^ (-(1 / 2 : ℝ)) + 6 * c ^ 3 * (N : ℝ)) *
              L ^ 2 * kernelHSSq μ H := by
        have ha0' : 0 ≤ a := ha0
        have h6c : 0 ≤ 6 * c ^ 3 := by positivity
        have h1 : a * E ≤ a * (100 * (∫ x : Phase, (∫ y : Phase, (H x y) ^ 2 ∂μ) ^ 2 ∂μ) +
            100 * (N : ℝ) ^ (-(1 / 2 : ℝ)) * L ^ 2 * kernelHSSq μ H) :=
          mul_le_mul_of_nonneg_left hE_bound ha0
        have h2 : 6 * c ^ 3 * G ≤ 6 * c ^ 3 * ((N : ℝ) * L ^ 2 * kernelHSSq μ H +
            3 * (N : ℝ) ^ 2 * ∫ x : Phase, (∫ y : Phase, (H x y) ^ 2 ∂μ) ^ 2 ∂μ) :=
          mul_le_mul_of_nonneg_left hG_bound h6c
        nlinarith [h1, h2]
      have hfinal_coeff : (a * 100 + 18 * c ^ 3 * (N : ℝ) ^ 2) *
              ∫ x : Phase, (∫ y : Phase, (H x y) ^ 2 ∂μ) ^ 2 ∂μ +
            (a * 100 * (N : ℝ) ^ (-(1 / 2 : ℝ)) + 6 * c ^ 3 * (N : ℝ)) *
              L ^ 2 * kernelHSSq μ H
          ≤ 100 * (∫ x : Phase, (∫ y : Phase, (H x y) ^ 2 ∂μ) ^ 2 ∂μ) +
            100 * (((N + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ))) * L ^ 2 * kernelHSSq μ H := by
        have hJ := step_coeff_J N hN
        have hK := step_coeff_K N hN
        have hJmult := mul_le_mul_of_nonneg_right hJ hJ_nonneg
        have hKmult := mul_le_mul_of_nonneg_right hK (mul_nonneg (sq_nonneg L) hK_nonneg)
        rw [hN1eq]
        have hJmult' : (a * 100 + 18 * c ^ 3 * (N : ℝ) ^ 2) *
              ∫ x : Phase, (∫ y : Phase, (H x y) ^ 2 ∂μ) ^ 2 ∂μ ≤
            100 * ∫ x : Phase, (∫ y : Phase, (H x y) ^ 2 ∂μ) ^ 2 ∂μ := by
          simpa only [a, c, one_div] using hJmult
        have hKmult' : (a * 100 * (N : ℝ) ^ (-(1 / 2 : ℝ)) + 6 * c ^ 3 * (N : ℝ)) *
              L ^ 2 * kernelHSSq μ H ≤
            100 * ((N : ℝ) + 1) ^ (-(1 / 2 : ℝ)) * L ^ 2 * kernelHSSq μ H := by
          simpa only [a, c, one_div, mul_assoc] using hKmult
        linarith [hJmult', hKmult']
      have hgoal := le_trans hmain_step (le_trans hcombine hfinal_coeff)
      simpa [hN1eq] using hgoal

end RieszChaos.ProofsB.M2PairFourth
