module

public import RieszChaos.ProofsB.S11Migrate.M7.StepIdentity.Idn2C
public import RieszChaos.ProofsB.S11Migrate.M7.M7BackgroundDefs

/-! # Background step identities (IDN part B, file D)

For a background update `t + 1` of a mark `k ∉ {i, j}`: the forcing identity, the velocity
and position identities (with the boundary value at offset zero), and the continuity of the
variation in the offset. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ContDiff InnerProductSpace

namespace RieszChaos.ProofsB.S11Migrate.M7

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S10Corrected

lemma idnb_lval_pos {row : ScalesRow} {N : ℕ} (hrow : IsSignScaleRow row) (hN : 1 ≤ N)
    (n t : ℕ) : 0 < m7BackgroundStepLval row n t N := by
  unfold m7BackgroundStepLval
  split_ifs
  · exact signBPrime_pos' row hN
  · exact signB_pos' row hN

/-- Relative background path of two marks `k` and `p'`. -/
noncomputable def idnb_bgDiff {N : ℕ} (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow)
    (Φ : ℝ → ℝ → Phase → Phase) (n : ℕ) (i j : Fin N) (t : ℕ) (k p' : Fin N)
    (σ q : ℝ) (Z : Config N) : Phase :=
  backgroundPath α χ row Φ n σ N i j t k q Z - backgroundPath α χ row Φ n σ N i j t p' q Z

/-- One summand of the background update integrand. -/
noncomputable def idnb_bgTerm {N : ℕ} (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow)
    (Φ : ℝ → ℝ → Phase → Phase) (n : ℕ) (i j : Fin N) (t : ℕ) (k p' : Fin N)
    (σ q : ℝ) (Z : Config N) : Pos :=
  predictionQ α χ row N (m7BackgroundStepLval row n t N)
    (position (idnb_bgDiff α χ row Φ n i j t k p' σ q Z))
    (velocity (idnb_bgDiff α χ row Φ n i j t k p' σ q Z))

lemma idnb_bgDiff_contDiff {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {Φ : ℝ → ℝ → Phase → Phase}
    {N : ℕ} (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) (hN : 1 ≤ N)
    (hΦ : ContDiff ℝ 1 (fun p : ℝ × ℝ × Phase => independentPath Φ p.1 p.2.1 p.2.2))
    (n : ℕ) (i j : Fin N) (t : ℕ) (k p' : Fin N) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N =>
      idnb_bgDiff α χ row Φ n i j t k p' p.1 p.2.1 p.2.2) :=
  (idnb_background_contDiff hχ hrow hN hΦ n i j t k).sub
    (idnb_background_contDiff hχ hrow hN hΦ n i j t p')

lemma idnb_bgTerm_contDiff {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {Φ : ℝ → ℝ → Phase → Phase}
    {N : ℕ} (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) (hN : 1 ≤ N)
    (hΦ : ContDiff ℝ 1 (fun p : ℝ × ℝ × Phase => independentPath Φ p.1 p.2.1 p.2.2))
    (n : ℕ) (i j : Fin N) (t : ℕ) (k p' : Fin N) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N =>
      idnb_bgTerm α χ row Φ n i j t k p' p.1 p.2.1 p.2.2) := by
  have hl : 0 < m7BackgroundStepLval row n t N := idnb_lval_pos hrow hN n t
  have hQ := idnb_predictionQ_contDiff (α := α) hχ row hN hl
  exact hQ.comp (idnb_bgDiff_contDiff hχ hrow hN hΦ n i j t k p')

/-- The integrand of one background update is `C¹` (restated for the chain rule). -/
lemma idnb_rhsB_contDiff' {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {Φ : ℝ → ℝ → Phase → Phase}
    {N : ℕ} (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) (hN : 1 ≤ N)
    (hΦ : ContDiff ℝ 1 (fun p : ℝ × ℝ × Phase => independentPath Φ p.1 p.2.1 p.2.2))
    (n : ℕ) (i j : Fin N) (t : ℕ) (k : Fin N) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N =>
      idnb_rhsB α χ row Φ n N i j t k p.1 p.2.1 p.2.2) := by
  unfold idnb_rhsB
  refine ContDiff.const_smul _ ?_
  exact ContDiff.sum (fun p' _ => idnb_bgTerm_contDiff (α := α) hχ hrow hN hΦ n i j t k p')

/-- The forcing of one background update is the chain-rule derivative `m7BackgroundStepDeriv`. -/
theorem idnb_bg_forcing {α T : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {f : ℝ → Phase → ℝ}
    (flow : IndependentVlasovFlow α T f)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    (hΦ : ContDiff ℝ 1 (fun p : ℝ × ℝ × Phase => independentPath flow.Φ p.1 p.2.1 p.2.2))
    (n : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (i j : Fin N) (t : ℕ) (k : Fin N)
    {Z : Config N} (r : ℝ) :
    mathcalTsGen α T N s r Z (fun σ q Z' => idnb_rhsB α χ row flow.Φ n N i j t k σ q Z') =
      m7BackgroundStepDeriv α T f χ row flow n s N i j t k r Z := by
  have hC : ∀ p' : Fin N, ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N =>
      idnb_bgTerm α χ row flow.Φ n i j t k p' p.1 p.2.1 p.2.2) := fun p' =>
    idnb_bgTerm_contDiff (α := α) hχ hrow hN hΦ n i j t k p'
  have hS : ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N =>
      ∑ p' ∈ (predictionIndexSet i j).erase k, idnb_bgTerm α χ row flow.Φ n i j t k p' p.1 p.2.1 p.2.2) :=
    ContDiff.sum (fun p' _ => hC p')
  have hl : 0 < m7BackgroundStepLval row n t N := idnb_lval_pos hrow hN n t
  have hQ := idnb_predictionQ_contDiff (α := α) hχ row hN hl
  have hrw : (fun σ q Z' => idnb_rhsB α χ row flow.Φ n N i j t k σ q Z') =
      fun σ q Z' => ((N : ℝ)⁻¹) • ∑ p' ∈ (predictionIndexSet i j).erase k,
        idnb_bgTerm α χ row flow.Φ n i j t k p' σ q Z' := rfl
  rw [hrw, idnb_tsGen_smul (G := fun σ q Z' => ∑ p' ∈ (predictionIndexSet i j).erase k,
      idnb_bgTerm α χ row flow.Φ n i j t k p' σ q Z') ((N : ℝ)⁻¹) hs hS]
  rw [idnb_tsGen_sum ((predictionIndexSet i j).erase k)
    (G := fun p' σ q Z' => idnb_bgTerm α χ row flow.Φ n i j t k p' σ q Z') hs
    (fun p' _ => hC p')]
  unfold m7BackgroundStepDeriv
  rw [one_div]
  congr 1
  refine Finset.sum_congr rfl (fun p' _ => ?_)
  have hX := idnb_bgDiff_contDiff (α := α) (χ := χ) (row := row) (Φ := flow.Φ) hχ hrow hN hΦ
    n i j t k p'
  have h1 := idnb_tsGen_comp (α := α) (T := T) (N := N) (s := s) (u := r) (Z := Z)
    (G := idnb_bgDiff α χ row flow.Φ n i j t k p')
    (Ψ := fun q : Pos × Pos => predictionQ α χ row N (m7BackgroundStepLval row n t N) q.1 q.2)
    hQ hs hX
  have h2 : mathcalTsGen α T N s r Z (idnb_bgDiff α χ row flow.Φ n i j t k p') =
      backgroundVariationTs α T χ row flow.Φ n s N i j t k r Z -
        backgroundVariationTs α T χ row flow.Φ n s N i j t p' r Z :=
    idnb_tsGen_sub (G₁ := fun σ q Z' => backgroundPath α χ row flow.Φ n σ N i j t k q Z')
      (G₂ := fun σ q Z' => backgroundPath α χ row flow.Φ n σ N i j t p' q Z') hs
      (idnb_background_contDiff hχ hrow hN hΦ n i j t k)
      (idnb_background_contDiff hχ hrow hN hΦ n i j t p')
  exact h1.trans (by rw [h2]; rfl)

/-- Boundary value of the background path at offset zero (for the relative path). -/
lemma idnb_bgDiff_zero {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {Φ : ℝ → ℝ → Phase → Phase}
    {N : ℕ} {i j : Fin N} {s : ℝ} (hid : ∀ z : Phase, Φ s s z = z) (t : ℕ) (k p' : Fin N)
    (n : ℕ) (Z : Config N) :
    idnb_bgDiff α χ row Φ n i j t k p' s 0 Z = Z k - Z p' := by
  unfold idnb_bgDiff
  rw [idnb_bg_zero s hid t k Z, idnb_bg_zero s hid t p' Z]

/-- Velocity identity of one background update, at any offset. -/
theorem idnb_bg_velocity_eq {α T : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {f : ℝ → Phase → ℝ}
    (flow : IndependentVlasovFlow α T f)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    (hΦ : ContDiff ℝ 1 (fun p : ℝ × ℝ × Phase => independentPath flow.Φ p.1 p.2.1 p.2.2))
    (n : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hid : ∀ z : Phase, flow.Φ s s z = z) (i j : Fin N) (t : ℕ) (k : Fin N)
    (hk : ¬ (k = i ∨ k = j)) {Z : Config N} (u : ℝ) :
    velocity (backgroundVariationTs α T χ row flow.Φ n s N i j (t + 1) k u Z) =
      m7BackgroundStepBoundary α χ row N i j k (m7BackgroundStepLval row n t N) Z +
        ∫ r in (0 : ℝ)..u, m7BackgroundStepDeriv α T f χ row flow n s N i j t k r Z := by
  have hG : ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N =>
      backgroundPath α χ row flow.Φ n p.1 N i j (t + 1) k p.2.1 p.2.2) :=
    idnb_background_contDiff hχ hrow hN hΦ n i j (t + 1) k
  have hrC := idnb_rhsB_contDiff' (α := α) hχ hrow hN hΦ n i j t k
  have hPrim : ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N =>
      ∫ q in (0 : ℝ)..p.2.1, idnb_rhsB α χ row flow.Φ n N i j t k p.1 q p.2.2) :=
    idnb_primitive_contDiff hrC
  have hvel : velocity (backgroundVariationTs α T χ row flow.Φ n s N i j (t + 1) k u Z) =
      mathcalTsGen α T N s u Z (fun σ q Z' =>
        velocity (backgroundPath α χ row flow.Φ n σ N i j (t + 1) k q Z')) :=
    (idnb_tsGen_vel (G := fun σ q Z' => backgroundPath α χ row flow.Φ n σ N i j (t + 1) k q Z')
      hs hG).symm
  rw [hvel, idnb_bg_fun_vel (t := t) hk]
  have hsplit : mathcalTsGen α T N s u Z (fun σ r Z' =>
      velocity (Z' k) + ∫ q in (0 : ℝ)..r, idnb_rhsB α χ row flow.Φ n N i j t k σ q Z') =
      mathcalTsGen α T N s u Z (fun _ _ Z' => velocity (Z' k)) +
        mathcalTsGen α T N s u Z (fun σ r Z' =>
          ∫ q in (0 : ℝ)..r, idnb_rhsB α χ row flow.Φ n N i j t k σ q Z') :=
    idnb_tsGen_add (G₁ := fun _ _ Z' => velocity (Z' k))
      (G₂ := fun σ r Z' => ∫ q in (0 : ℝ)..r, idnb_rhsB α χ row flow.Φ n N i j t k σ q Z')
      hs (idnb_vel_mark_contDiff k) hPrim
  rw [hsplit, idnb_tsGen_velocity k hs,
    idnb_tsGen_primitive (g := fun σ q Z' => idnb_rhsB α χ row flow.Φ n N i j t k σ q Z') hs hrC]
  have hint : ∫ r in (0 : ℝ)..u, mathcalTsGen α T N s r Z
      (fun σ q Z' => idnb_rhsB α χ row flow.Φ n N i j t k σ q Z') =
      ∫ r in (0 : ℝ)..u, m7BackgroundStepDeriv α T f χ row flow n s N i j t k r Z :=
    intervalIntegral.integral_congr (fun r _ => idnb_bg_forcing flow hχ hrow hN hΦ n hs i j t k r)
  rw [hint]
  have hz : ∀ p', backgroundPath α χ row flow.Φ n s N i j t p' 0 Z = Z p' :=
    fun p' => idnb_bg_zero s hid t p' Z
  have hr0 : idnb_rhsB α χ row flow.Φ n N i j t k s 0 Z =
      ((N : ℝ)⁻¹) • ∑ p' ∈ (predictionIndexSet i j).erase k,
        predictionQ α χ row N (m7BackgroundStepLval row n t N)
          (position (Z k - Z p')) (velocity (Z k - Z p')) := by
    unfold idnb_rhsB
    simp only [hz, m7BackgroundStepLval]
  unfold m7BackgroundStepBoundary
  rw [hr0, one_div]
  simp only [m7BackgroundStepLval] at *
  abel

/-- Position identity of one background update: the position variation is the integral of
the velocity variation. -/
theorem idnb_bg_position_eq {α T : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {f : ℝ → Phase → ℝ}
    (flow : IndependentVlasovFlow α T f)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    (hΦ : ContDiff ℝ 1 (fun p : ℝ × ℝ × Phase => independentPath flow.Φ p.1 p.2.1 p.2.2))
    (n : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hid : ∀ z : Phase, flow.Φ s s z = z) (i j : Fin N) (t : ℕ) (k : Fin N)
    (hk : ¬ (k = i ∨ k = j)) {Z : Config N} (u : ℝ) :
    position (backgroundVariationTs α T χ row flow.Φ n s N i j (t + 1) k u Z) =
      ∫ r in (0 : ℝ)..u,
        velocity (backgroundVariationTs α T χ row flow.Φ n s N i j (t + 1) k r Z) := by
  have hG : ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N =>
      backgroundPath α χ row flow.Φ n p.1 N i j (t + 1) k p.2.1 p.2.2) :=
    idnb_background_contDiff hχ hrow hN hΦ n i j (t + 1) k
  have hrC := idnb_rhsB_contDiff' (α := α) hχ hrow hN hΦ n i j t k
  have hPrim : ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N =>
      ∫ q in (0 : ℝ)..p.2.1, idnb_rhsB α χ row flow.Φ n N i j t k p.1 q p.2.2) :=
    idnb_primitive_contDiff hrC
  have hHC : ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N =>
      velocity (p.2.2 k) + ∫ q in (0 : ℝ)..p.2.1, idnb_rhsB α χ row flow.Φ n N i j t k p.1 q p.2.2) :=
    (idnb_vel_mark_contDiff k).add hPrim
  have hpos : position (backgroundVariationTs α T χ row flow.Φ n s N i j (t + 1) k u Z) =
      mathcalTsGen α T N s u Z (fun σ q Z' =>
        position (backgroundPath α χ row flow.Φ n σ N i j (t + 1) k q Z')) :=
    (idnb_tsGen_pos (G := fun σ q Z' => backgroundPath α χ row flow.Φ n σ N i j (t + 1) k q Z')
      hs hG).symm
  rw [hpos, idnb_bg_fun_pos (t := t) hk]
  have hsplit : mathcalTsGen α T N s u Z (fun σ r Z' =>
      position (Z' k) + ∫ r' in (0 : ℝ)..r,
        (velocity (Z' k) + ∫ q in (0 : ℝ)..r', idnb_rhsB α χ row flow.Φ n N i j t k σ q Z')) =
      mathcalTsGen α T N s u Z (fun _ _ Z' => position (Z' k)) +
        mathcalTsGen α T N s u Z (fun σ r Z' => ∫ r' in (0 : ℝ)..r,
          (velocity (Z' k) + ∫ q in (0 : ℝ)..r', idnb_rhsB α χ row flow.Φ n N i j t k σ q Z')) :=
    idnb_tsGen_add (G₁ := fun _ _ Z' => position (Z' k))
      (G₂ := fun σ r Z' => ∫ r' in (0 : ℝ)..r,
        (velocity (Z' k) + ∫ q in (0 : ℝ)..r', idnb_rhsB α χ row flow.Φ n N i j t k σ q Z'))
      hs (idnb_pos_mark_contDiff k)
      (idnb_primitive_contDiff (g := fun σ r Z' => velocity (Z' k) +
        ∫ q in (0 : ℝ)..r, idnb_rhsB α χ row flow.Φ n N i j t k σ q Z') hHC)
  rw [hsplit, idnb_tsGen_pos_mark k hs,
    idnb_tsGen_primitive (g := fun σ q Z' => velocity (Z' k) + ∫ q' in (0 : ℝ)..q,
      idnb_rhsB α χ row flow.Φ n N i j t k σ q' Z') hs hHC]
  have hHpt : ∀ r : ℝ, mathcalTsGen α T N s r Z (fun σ q Z' => velocity (Z' k) +
      ∫ q' in (0 : ℝ)..q, idnb_rhsB α χ row flow.Φ n N i j t k σ q' Z') =
      velocity (backgroundVariationTs α T χ row flow.Φ n s N i j (t + 1) k r Z) := by
    intro r
    show _ = velocity (mathcalTsGen α T N s r Z
      (fun σ q Z' => backgroundPath α χ row flow.Φ n σ N i j (t + 1) k q Z'))
    rw [← idnb_tsGen_vel (G := fun σ q Z' => backgroundPath α χ row flow.Φ n σ N i j (t + 1) k q Z')
      hs hG]
    rw [idnb_bg_fun_vel (t := t) hk]
  rw [intervalIntegral.integral_congr (fun r _ => hHpt r)]
  simp only [intervalIntegral.integral_same, add_zero]
  abel

/-- Continuity of the background variation in the offset. -/
theorem idnb_bg_cont {α T : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {f : ℝ → Phase → ℝ}
    (flow : IndependentVlasovFlow α T f)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    (hΦ : ContDiff ℝ 1 (fun p : ℝ × ℝ × Phase => independentPath flow.Φ p.1 p.2.1 p.2.2))
    (n : ℕ) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (i j : Fin N) (t : ℕ) (k : Fin N)
    {Z : Config N} :
    ContinuousOn (fun r : ℝ => backgroundVariationTs α T χ row flow.Φ n s N i j t k r Z)
      (Set.Icc (0 : ℝ) (signH row N)) :=
  (idnb_tsGen_continuous (G := fun σ q Z' => backgroundPath α χ row flow.Φ n σ N i j t k q Z')
    hs (idnb_background_contDiff hχ hrow hN hΦ n i j t k)).continuousOn

end RieszChaos.ProofsB.S11Migrate.M7
