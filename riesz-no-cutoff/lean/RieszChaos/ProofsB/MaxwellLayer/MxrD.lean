module

public import RieszChaos.ProofsB.MaxwellLayer.MxrA

/-! # Calculus of jets: joint continuity, sums, derivatives and bilinear maps

The joint continuity of all phase derivatives is reduced to the continuity of the function itself
by the recursion `D^{n+1} G = D^n (DG)`, and products are handled by the Leibniz rule for bilinear
maps. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal ContDiff

namespace RieszChaos.ProofsB.Mxw

/-- The `n`-th phase derivative of `G` is jointly continuous on `[0,T+1] × Phase`. -/
def MxrCont {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (T : ℝ) (n : ℕ)
    (G : ℝ → Phase → E) : Prop :=
  ContinuousOn (fun p : ℝ × Phase => iteratedFDeriv ℝ n (G p.1) p.2)
    (profileTimeInterval T ×ˢ (univ : Set Phase))

/-- Order zero: joint continuity of the function itself. -/
theorem mxr_cont_zero_iff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ℝ}
    {G : ℝ → Phase → E} :
    MxrCont T 0 G ↔ ContinuousOn (fun p : ℝ × Phase => G p.1 p.2)
      (profileTimeInterval T ×ˢ (univ : Set Phase)) := by
  unfold MxrCont
  have key : (fun p : ℝ × Phase => iteratedFDeriv ℝ 0 (G p.1) p.2) =
      (continuousMultilinearCurryFin0 ℝ Phase E).symm.toHomeomorph ∘
        (fun p : ℝ × Phase => G p.1 p.2) := by
    funext p
    rw [iteratedFDeriv_zero_eq_comp]
    rfl
  rw [key, Homeomorph.comp_continuousOn_iff]

/-- Raising the order: `D^{n+1} G` is the `n`-th derivative of `DG`, up to a linear isometry. -/
theorem mxr_cont_succ_iff {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ℝ} {n : ℕ}
    {G : ℝ → Phase → E} :
    MxrCont T (n + 1) G ↔ MxrCont T n (fun s z => fderiv ℝ (G s) z) := by
  unfold MxrCont
  have key : (fun p : ℝ × Phase => iteratedFDeriv ℝ (n + 1) (G p.1) p.2) =
      (continuousMultilinearCurryRightEquiv' ℝ n Phase E).symm.toHomeomorph ∘
        (fun p : ℝ × Phase => iteratedFDeriv ℝ n (fun y => fderiv ℝ (G p.1) y) p.2) := by
    funext p
    rw [iteratedFDeriv_succ_eq_comp_right]
    rfl
  rw [key, Homeomorph.comp_continuousOn_iff]

/-- The order-zero bound `1 ≤ ⟨z⟩`. -/
theorem mxr_one_le_bracket (z : Phase) : 1 ≤ japaneseBracket z := by
  unfold japaneseBracket
  exact le_trans (le_of_eq Real.sqrt_one.symm)
    (Real.sqrt_le_sqrt (by linarith [phaseNormSq_nonneg z]))

/-- Powers of the bracket are monotone in the exponent. -/
theorem mxr_bracket_pow_le (z : Phase) {a c : ℕ} (h : a ≤ c) :
    japaneseBracket z ^ a ≤ japaneseBracket z ^ c :=
  pow_le_pow_right₀ (mxr_one_le_bracket z) h

/-- Sums of jointly continuous families. -/
theorem mxr_cont_add {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : ℝ} {n : ℕ}
    {A B : ℝ → Phase → E}
    (hA : ∀ s ∈ profileTimeInterval T, ContDiff ℝ (⊤ : ℕ∞) (A s))
    (hB : ∀ s ∈ profileTimeInterval T, ContDiff ℝ (⊤ : ℕ∞) (B s))
    (hAc : MxrCont T n A) (hBc : MxrCont T n B) :
    MxrCont T n (fun s z => A s z + B s z) := by
  unfold MxrCont at *
  have hEq : EqOn (fun p : ℝ × Phase => iteratedFDeriv ℝ n ((fun s z => A s z + B s z) p.1) p.2)
      (fun p : ℝ × Phase => iteratedFDeriv ℝ n (A p.1) p.2 + iteratedFDeriv ℝ n (B p.1) p.2)
      (profileTimeInterval T ×ˢ (univ : Set Phase)) := by
    rintro ⟨s, z⟩ ⟨hs, -⟩
    have h1 : iteratedFDeriv ℝ n (A s + B s) z = iteratedFDeriv ℝ n (A s) z +
        iteratedFDeriv ℝ n (B s) z :=
      iteratedFDeriv_add_apply ((hA s hs).of_le (by exact_mod_cast le_top)).contDiffAt
        ((hB s hs).of_le (by exact_mod_cast le_top)).contDiffAt
    exact h1
  exact (hAc.add hBc).congr hEq

/-- Joint continuity of bilinear products of jointly continuous families of all orders. -/
theorem mxr_cont_bilin (n : ℕ) : ∀ {E F K : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup K] [NormedSpace ℝ K] {T : ℝ}
    (b : E →L[ℝ] F →L[ℝ] K) {G : ℝ → Phase → E} {H : ℝ → Phase → F},
    (∀ s ∈ profileTimeInterval T, ContDiff ℝ (⊤ : ℕ∞) (G s)) →
    (∀ s ∈ profileTimeInterval T, ContDiff ℝ (⊤ : ℕ∞) (H s)) →
    (∀ m : ℕ, MxrCont T m G) → (∀ m : ℕ, MxrCont T m H) →
    MxrCont T n (fun s z => b (G s z) (H s z)) := by
  induction n with
  | zero =>
    intro E F K _ _ _ _ _ _ T b G H _ _ hGm hHm
    rw [mxr_cont_zero_iff]
    have hG0 := mxr_cont_zero_iff.1 (hGm 0)
    have hH0 := mxr_cont_zero_iff.1 (hHm 0)
    exact ContinuousOn.clm_apply (b.continuous.comp_continuousOn hG0) hH0
  | succ n ih =>
    intro E F K _ _ _ _ _ _ T b G H hGs hHs hGm hHm
    rw [mxr_cont_succ_iff]
    -- the two bilinear maps appearing in the Leibniz rule
    let B1 : (Phase →L[ℝ] E) →L[ℝ] F →L[ℝ] (Phase →L[ℝ] K) :=
      ((ContinuousLinearMap.compL ℝ Phase E K).comp b.flip).flip
    let B2 : E →L[ℝ] (Phase →L[ℝ] F) →L[ℝ] (Phase →L[ℝ] K) :=
      (ContinuousLinearMap.compL ℝ Phase F K).comp b
    have hdG : ∀ s ∈ profileTimeInterval T, ContDiff ℝ (⊤ : ℕ∞) (fun z => fderiv ℝ (G s) z) :=
      fun s hs => (hGs s hs).fderiv_right (m := (⊤ : ℕ∞)) (by simp)
    have hdH : ∀ s ∈ profileTimeInterval T, ContDiff ℝ (⊤ : ℕ∞) (fun z => fderiv ℝ (H s) z) :=
      fun s hs => (hHs s hs).fderiv_right (m := (⊤ : ℕ∞)) (by simp)
    have hm1 : ∀ m : ℕ, MxrCont T m (fun s z => fderiv ℝ (G s) z) := fun m =>
      mxr_cont_succ_iff.1 (hGm (m + 1))
    have hm2 : ∀ m : ℕ, MxrCont T m (fun s z => fderiv ℝ (H s) z) := fun m =>
      mxr_cont_succ_iff.1 (hHm (m + 1))
    have hc1 : MxrCont T n (fun s z => B1 (fderiv ℝ (G s) z) (H s z)) :=
      ih B1 hdG hHs hm1 hHm
    have hc2 : MxrCont T n (fun s z => B2 (G s z) (fderiv ℝ (H s) z)) :=
      ih B2 hGs hdH hGm hm2
    have hB1c : ContDiff ℝ (⊤ : ℕ∞) B1 := ContinuousLinearMap.contDiff _
    have hB2c : ContDiff ℝ (⊤ : ℕ∞) B2 := ContinuousLinearMap.contDiff _
    have hsmooth1 : ∀ s ∈ profileTimeInterval T,
        ContDiff ℝ (⊤ : ℕ∞) (fun z => B1 (fderiv ℝ (G s) z) (H s z)) := fun s hs => by
      have h := (hB1c.comp (hdG s hs)).clm_apply (hHs s hs)
      exact h
    have hsmooth2 : ∀ s ∈ profileTimeInterval T,
        ContDiff ℝ (⊤ : ℕ∞) (fun z => B2 (G s z) (fderiv ℝ (H s) z)) := fun s hs => by
      have h := (hB2c.comp (hGs s hs)).clm_apply (hdH s hs)
      exact h
    have hsum := mxr_cont_add (A := fun s z => B2 (G s z) (fderiv ℝ (H s) z))
      (B := fun s z => B1 (fderiv ℝ (G s) z) (H s z)) hsmooth2 hsmooth1 hc2 hc1
    unfold MxrCont at hsum ⊢
    refine hsum.congr ?_
    rintro ⟨s, z⟩ ⟨hs, -⟩
    have hfun : (fun w => fderiv ℝ (fun y => b (G s y) (H s y)) w) =
        fun w => B2 (G s w) (fderiv ℝ (H s) w) + B1 (fderiv ℝ (G s) w) (H s w) := by
      funext w
      have hGw := (hGs s hs).differentiable (by simp) w
      have hHw := (hHs s hs).differentiable (by simp) w
      rw [ContinuousLinearMap.fderiv_of_bilinear b hGw hHw]
      refine ContinuousLinearMap.ext fun v => ?_
      simp [B1, B2, ContinuousLinearMap.precompR, ContinuousLinearMap.precompL]
    show iteratedFDeriv ℝ n (fun w => fderiv ℝ (fun y => b (G s y) (H s y)) w) z = _
    rw [hfun]

/-! ## The rules of `MxrA` for sums, derivatives and bilinear products -/

/-- The sum of two jets is a jet of the same order. -/
theorem mxr_add : MxrAdd := by
  intro F _ _ T j G H hT hG hH
  refine ⟨fun s hs => (hG.smooth s hs).add (hH.smooth s hs), fun n => ?_, fun n => ?_⟩
  · exact mxr_cont_add hG.smooth hH.smooth (hG.cont n) (hH.cont n)
  · obtain ⟨kG, CG, hCG0, hCG⟩ := (fun n => hG.bound n : ∀ n, _) n
    obtain ⟨kH, CH, hCH0, hCH⟩ := (fun n => hH.bound n : ∀ n, _) n
    refine ⟨max kG kH, CG + CH, add_nonneg hCG0 hCH0, fun s hs z => ?_⟩
    have hs0 : 0 ≤ s := hs.1
    have hadd : iteratedFDeriv ℝ n (fun w => G s w + H s w) z =
        iteratedFDeriv ℝ n (G s) z + iteratedFDeriv ℝ n (H s) z :=
      iteratedFDeriv_add_apply ((hG.smooth s hs).of_le (by exact_mod_cast le_top)).contDiffAt
        ((hH.smooth s hs).of_le (by exact_mod_cast le_top)).contDiffAt
    have hb := mxr_one_le_bracket z
    have h1 := hCG s hs z
    have h2 := hCH s hs z
    have hk1 : japaneseBracket z ^ kG ≤ japaneseBracket z ^ max kG kH :=
      mxr_bracket_pow_le z (le_max_left _ _)
    have hk2 : japaneseBracket z ^ kH ≤ japaneseBracket z ^ max kG kH :=
      mxr_bracket_pow_le z (le_max_right _ _)
    have hpow : 0 ≤ s ^ j := pow_nonneg hs0 j
    rw [hadd]
    calc ‖iteratedFDeriv ℝ n (G s) z + iteratedFDeriv ℝ n (H s) z‖
        ≤ ‖iteratedFDeriv ℝ n (G s) z‖ + ‖iteratedFDeriv ℝ n (H s) z‖ := norm_add_le _ _
      _ ≤ CG * s ^ j * japaneseBracket z ^ kG + CH * s ^ j * japaneseBracket z ^ kH := add_le_add h1 h2
      _ ≤ CG * s ^ j * japaneseBracket z ^ max kG kH + CH * s ^ j * japaneseBracket z ^ max kG kH := by
          gcongr
      _ = (CG + CH) * s ^ j * japaneseBracket z ^ max kG kH := by ring

/-- The phase derivative of a jet is a jet of the same order. -/
theorem mxr_deriv : MxrDeriv := by
  intro F _ _ T j G hG
  refine ⟨fun s hs => ?_, fun n => ?_, fun n => ?_⟩
  · exact (hG.smooth s hs).fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  · exact mxr_cont_succ_iff.1 (hG.cont (n + 1))
  · obtain ⟨k, C, hC0, hC⟩ := hG.bound (n + 1)
    refine ⟨k, C, hC0, fun s hs z => ?_⟩
    have := hC s hs z
    rw [norm_iteratedFDeriv_fderiv]
    exact this

/-- Bilinear products of jets: the orders add up. -/
theorem mxr_bilin : MxrBilin := by
  intro E F K _ _ _ _ _ _ T i j G H b hT hG hH
  refine ⟨fun s hs => ?_, fun n => ?_, fun n => ?_⟩
  · exact (ContinuousLinearMap.contDiff b).comp (hG.smooth s hs) |>.clm_apply (hH.smooth s hs)
  · exact mxr_cont_bilin n b hG.smooth hH.smooth hG.cont hH.cont
  · choose kG CG hCG0 hCG using hG.bound
    choose kH CH hCH0 hCH using hH.bound
    set K : ℕ := ∑ m ∈ Finset.range (n + 1), (kG m + kH (n - m)) with hK
    refine ⟨K, ‖b‖ * ∑ m ∈ Finset.range (n + 1), ((n.choose m : ℝ) * CG m * CH (n - m)),
      ?_, fun s hs z => ?_⟩
    · exact mul_nonneg (norm_nonneg b) (Finset.sum_nonneg fun m _ =>
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hCG0 m)) (hCH0 (n - m)))
    have hs0 : 0 ≤ s := hs.1
    have hpow0 : 0 ≤ s ^ i := pow_nonneg hs0 i
    have hpow1 : 0 ≤ s ^ j := pow_nonneg hs0 j
    have hb1 := mxr_one_le_bracket z
    have hbound := ContinuousLinearMap.norm_iteratedFDeriv_le_of_bilinear b
      (hG.smooth s hs) (hH.smooth s hs) z (N := (⊤ : ℕ∞)) (n := n) (by exact_mod_cast le_top)
    have hterm : ∀ m ∈ Finset.range (n + 1),
        (n.choose m : ℝ) * ‖iteratedFDeriv ℝ m (G s) z‖ * ‖iteratedFDeriv ℝ (n - m) (H s) z‖ ≤
          ((n.choose m : ℝ) * CG m * CH (n - m)) * (s ^ (i + j) * japaneseBracket z ^ K) := by
      intro m hm
      have hmK : kG m + kH (n - m) ≤ K :=
        Finset.single_le_sum (f := fun m => kG m + kH (n - m)) (fun _ _ => Nat.zero_le _) hm
      have hX := hCG m s hs z
      have hY := hCH (n - m) s hs z
      have hX0 : 0 ≤ ‖iteratedFDeriv ℝ m (G s) z‖ := norm_nonneg _
      have hY0 : 0 ≤ ‖iteratedFDeriv ℝ (n - m) (H s) z‖ := norm_nonneg _
      have hc : (0 : ℝ) ≤ (n.choose m : ℝ) := Nat.cast_nonneg _
      have hbz : (0 : ℝ) ≤ japaneseBracket z := zero_le_one.trans hb1
      have hXY : ‖iteratedFDeriv ℝ m (G s) z‖ * ‖iteratedFDeriv ℝ (n - m) (H s) z‖ ≤
          (CG m * s ^ i * japaneseBracket z ^ kG m) *
            (CH (n - m) * s ^ j * japaneseBracket z ^ kH (n - m)) :=
        mul_le_mul hX hY hY0
          (mul_nonneg (mul_nonneg (hCG0 m) hpow0) (pow_nonneg hbz _))
      have hpowK : japaneseBracket z ^ kG m * japaneseBracket z ^ kH (n - m) ≤
          japaneseBracket z ^ K := by
        rw [← pow_add]
        exact mxr_bracket_pow_le z hmK
      have hcCC : 0 ≤ CG m * CH (n - m) := mul_nonneg (hCG0 m) (hCH0 (n - m))
      calc (n.choose m : ℝ) * ‖iteratedFDeriv ℝ m (G s) z‖ * ‖iteratedFDeriv ℝ (n - m) (H s) z‖
          = (n.choose m : ℝ) * (‖iteratedFDeriv ℝ m (G s) z‖ *
              ‖iteratedFDeriv ℝ (n - m) (H s) z‖) := by ring
        _ ≤ (n.choose m : ℝ) * ((CG m * s ^ i * japaneseBracket z ^ kG m) *
              (CH (n - m) * s ^ j * japaneseBracket z ^ kH (n - m))) :=
            mul_le_mul_of_nonneg_left hXY hc
        _ = ((n.choose m : ℝ) * CG m * CH (n - m)) *
              (s ^ (i + j) * (japaneseBracket z ^ kG m * japaneseBracket z ^ kH (n - m))) := by
            rw [pow_add]; ring
        _ ≤ ((n.choose m : ℝ) * CG m * CH (n - m)) * (s ^ (i + j) * japaneseBracket z ^ K) := by
            refine mul_le_mul_of_nonneg_left ?_ ?_
            · exact mul_le_mul_of_nonneg_left hpowK (pow_nonneg hs0 _)
            · exact mul_nonneg (mul_nonneg hc (hCG0 m)) (hCH0 (n - m))
    calc ‖iteratedFDeriv ℝ n (fun y => b (G s y) (H s y)) z‖
        ≤ ‖b‖ * ∑ m ∈ Finset.range (n + 1), (n.choose m : ℝ) * ‖iteratedFDeriv ℝ m (G s) z‖ *
            ‖iteratedFDeriv ℝ (n - m) (H s) z‖ := hbound
      _ ≤ ‖b‖ * ∑ m ∈ Finset.range (n + 1), ((n.choose m : ℝ) * CG m * CH (n - m)) *
            (s ^ (i + j) * japaneseBracket z ^ K) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (norm_nonneg b)
      _ = ‖b‖ * ((∑ m ∈ Finset.range (n + 1), ((n.choose m : ℝ) * CG m * CH (n - m))) *
            (s ^ (i + j) * japaneseBracket z ^ K)) := by
          rw [← Finset.sum_mul]
      _ = ‖b‖ * (∑ m ∈ Finset.range (n + 1), ((n.choose m : ℝ) * CG m * CH (n - m))) *
            s ^ (i + j) * japaneseBracket z ^ K := by ring

/-! ## Elementary jets: constants, polynomial weights, linear maps, powers of time -/

/-- The norm of a phase point is at most the bracket. -/
theorem mxr_norm_le_bracket (z : Phase) : ‖z‖ ≤ japaneseBracket z := by
  have h2 : ‖z‖ ^ 2 ≤ 1 + phaseNormSq z := by
    unfold phaseNormSq
    rw [Prod.norm_def]
    rcases le_total ‖z.1‖ ‖z.2‖ with h | h
    · rw [max_eq_right h]
      nlinarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖]
    · rw [max_eq_left h]
      nlinarith [sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖]
  unfold japaneseBracket
  calc ‖z‖ = Real.sqrt (‖z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ ≤ Real.sqrt (1 + phaseNormSq z) := Real.sqrt_le_sqrt h2

/-- A constant family is a jet of order zero. -/
theorem mxr_jet_const {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (T : ℝ) (c : F) :
    MxrJet T 0 (fun (_ : ℝ) (_ : Phase) => c) := by
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (fun _ : Phase => c) := contDiff_const
  refine ⟨fun _ _ => contDiff_const, fun n => ?_, fun n => ?_⟩
  · exact ((hcd.continuous_iteratedFDeriv (m := n) (by exact_mod_cast le_top)).comp
      continuous_snd).continuousOn
  · by_cases hn : n = 0
    · subst hn
      refine ⟨0, ‖c‖, norm_nonneg _, fun s _ z => ?_⟩
      simp [norm_iteratedFDeriv_zero]
    · refine ⟨0, 0, le_rfl, fun s _ z => ?_⟩
      simp [iteratedFDeriv_const_of_ne hn]

/-- A smooth function of the phase with polynomially bounded derivatives is a jet of order zero. -/
theorem mxr_jet_of_poly {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (T : ℝ)
    (h : Phase → F) (hh : ContDiff ℝ (⊤ : ℕ∞) h)
    (hp : ∀ n : ℕ, ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ z : Phase,
      ‖iteratedFDeriv ℝ n h z‖ ≤ C * japaneseBracket z ^ k) :
    MxrJet T 0 (fun (_ : ℝ) (z : Phase) => h z) := by
  refine ⟨fun _ _ => hh, fun n => ?_, fun n => ?_⟩
  · exact ((hh.continuous_iteratedFDeriv (m := n) (by exact_mod_cast le_top)).comp
      continuous_snd).continuousOn
  · obtain ⟨k, C, hC0, hC⟩ := hp n
    refine ⟨k, C, hC0, fun s _ z => ?_⟩
    simpa using hC z

/-- A continuous linear map of the phase variable is a jet of order zero. -/
theorem mxr_jet_clm_phase {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (T : ℝ)
    (L : Phase →L[ℝ] F) : MxrJet T 0 (fun (_ : ℝ) (z : Phase) => L z) := by
  refine mxr_jet_of_poly T L (L.contDiff) ?_
  intro n
  rcases n with _ | _ | m
  · refine ⟨1, ‖L‖, norm_nonneg _, fun z => ?_⟩
    rw [norm_iteratedFDeriv_zero]
    calc ‖L z‖ ≤ ‖L‖ * ‖z‖ := L.le_opNorm z
      _ ≤ ‖L‖ * japaneseBracket z := mul_le_mul_of_nonneg_left (mxr_norm_le_bracket z)
          (norm_nonneg _)
      _ = ‖L‖ * japaneseBracket z ^ 1 := by ring
  · refine ⟨0, ‖L‖, norm_nonneg _, fun z => ?_⟩
    rw [norm_iteratedFDeriv_one, ContinuousLinearMap.fderiv]
    simp
  · refine ⟨0, 0, le_rfl, fun z => ?_⟩
    have h1 : iteratedFDeriv ℝ (m + 1) (fderiv ℝ L) = iteratedFDeriv ℝ (m + 1) (fun _ : Phase => L) := by
      congr 1
      funext y
      exact ContinuousLinearMap.fderiv L
    have h2 : ‖iteratedFDeriv ℝ (m + 2) (⇑L) z‖ = ‖iteratedFDeriv ℝ (m + 1) (fderiv ℝ (⇑L)) z‖ :=
      (norm_iteratedFDeriv_fderiv).symm
    rw [h2, h1, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero m)]
    simp

/-- The composition of a jet with a fixed continuous linear map of the values. -/
theorem mxr_jet_clm_value {F K : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup K] [NormedSpace ℝ K] {T : ℝ} {j : ℕ} {G : ℝ → Phase → F}
    (hT : 0 < T) (L : F →L[ℝ] K) (hG : MxrJet T j G) : MxrJet T j (fun s z => L (G s z)) := by
  have hb := mxr_bilin (E := F →L[ℝ] K) (F := F) (K := K)
    (ContinuousLinearMap.apply ℝ K (E' := F)).flip hT (mxr_jet_const T L) hG
  simpa using hb

/-- Multiplication by a power of time raises the order by that power. -/
theorem mxr_jet_time_pow (T : ℝ) (i : ℕ) : MxrJet T i (fun (s : ℝ) (_ : Phase) => s ^ i) := by
  refine ⟨fun _ _ => contDiff_const, fun n => ?_, fun n => ?_⟩
  · by_cases hn : n = 0
    · subst hn
      have hc : Continuous (fun p : ℝ × Phase => p.1 ^ i) := continuous_fst.pow i
      exact mxr_cont_zero_iff (G := fun (s : ℝ) (_ : Phase) => s ^ i) |>.2 hc.continuousOn
    · simp only [iteratedFDeriv_const_of_ne hn, Pi.zero_apply]
      exact continuousOn_const
  · refine ⟨0, 1, zero_le_one, fun s hs z => ?_⟩
    have hs0 : 0 ≤ s := hs.1
    have hsi : 0 ≤ s ^ i := pow_nonneg hs0 i
    by_cases hn : n = 0
    · subst hn
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_pow, abs_of_nonneg hs0]
      simp
    · simp only [iteratedFDeriv_const_of_ne hn, Pi.zero_apply, norm_zero]
      simp [hsi]
