module

public import RieszChaos.ProofsB.CutM1.ProfileCore
public import RieszChaos.ProofsB.S11.GoodComplement.Crude7

/-!
# Coordinatewise Lipschitz bounds for the crude paths, arbitrary profile

Adapted from `S11/GoodComplement/Crude3Core` and `Crude3`: the only
`BaseProfile` use was `hT : 0 < T`; all field bounds are kept separately.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology InnerProductSpace

namespace RieszChaos.ProofsB.CutM1

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S11

lemma m1_coordLip_independentPath
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hT : 0 < T) (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ r ∈ profileTimeInterval T, ∀ z z' : Phase,
      dist (Φ r s z) (Φ r s z') ≤ M * dist z z')
    {N : ℕ} (k : Fin N) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    CoordLip (fun Z : Config N => independentPath Φ s r (Z k)) M := by
  have hsr : s + r ∈ profileTimeInterval T :=
    ⟨by linarith [hs.1, hr.1], by linarith [hs.2, hr.2]⟩
  intro Z l z z'
  by_cases hlk : l = k
  · subst hlk
    simp only [independentPath]
    have h1 : Function.update Z l z l = z := by simp
    have h2 : Function.update Z l z' l = z' := by simp
    rw [h1, h2]
    have h := hM (s + r) hsr z z'
    simpa [dist_eq_norm] using h
  · have h1 : Function.update Z l z k = Z k := by
      exact Function.update_of_ne (a := k) (a' := l) (Ne.symm hlk) z Z
    have h2 : Function.update Z l z' k = Z k := by
      exact Function.update_of_ne (a := k) (a' := l) (Ne.symm hlk) z' Z
    simp only [independentPath, h1, h2, sub_self, norm_zero]
    exact mul_nonneg hM0 (norm_nonneg _)

set_option maxHeartbeats 400000 in
theorem m1_coordLip_backgroundPath
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    {Φ : ℝ → ℝ → Phase → Phase}
    (hT : 0 < T) (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (n : ℕ) (i j : Fin N)
    {Lq M : ℝ} (hLq0 : 0 ≤ Lq) (hM0 : 0 ≤ M)
    (hM : ∀ r ∈ profileTimeInterval T, ∀ z z' : Phase,
      dist (Φ r s z) (Φ r s z') ≤ M * dist z z')
    (hLq : ∀ (lval : ℝ), (lval = signB row N ∨ lval = signBPrime row N) →
      ∀ p q : Phase,
        ‖(fun p : Phase => predictionQ α χ row N lval p.1 p.2) p -
          (fun p : Phase => predictionQ α χ row N lval p.1 p.2) q‖ ≤ Lq * ‖p - q‖) :
    ∀ t k, ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
      CoordLip (fun Z : Config N => backgroundPath α χ row Φ n s N i j t k r Z)
        (bgLip Lq M t) := by
  intro t
  induction t with
  | zero =>
    intro k r hr
    have hr1 : r ≤ 1 := le_trans hr.2 (signH_le_one'' row hrow hN)
    have h := m1_coordLip_independentPath (α := α) (T := T) (f := f) hT hΦ hs hM0 hM k ⟨hr.1, hr1⟩
    have hfun : (fun Z : Config N => backgroundPath α χ row Φ n s N i j 0 k r Z) =
        fun Z : Config N => independentPath Φ s r (Z k) := by
      funext Z; simp [backgroundPath]
    intro Z l z z'
    have := h Z l z z'
    rw [hfun]
    exact this
  | succ t ih =>
    intro k r hr
    have hr0 : 0 ≤ r := hr.1
    have hr1 : r ≤ 1 := le_trans hr.2 (signH_le_one'' row hrow hN)
    by_cases hk : k = i ∨ k = j
    · have h := m1_coordLip_independentPath (α := α) (T := T) (f := f) hT hΦ hs hM0 hM k
        ⟨hr.1, hr1⟩
      have hfun : (fun Z : Config N => backgroundPath α χ row Φ n s N i j (t + 1) k r Z) =
          fun Z : Config N => independentPath Φ s r (Z k) := by
        funext Z; simp [backgroundPath, hk]
      intro Z l z z'
      have h' := h Z l z z'
      rw [hfun]
      exact le_trans h' (mul_le_mul_of_nonneg_right
        (le_bgLip hLq0 hM0 (t + 1)) (norm_nonneg _))
    · have hnot : ¬ (k = i ∨ k = j) := hk
      have hfunZ : ∀ Z : Config N,
          backgroundPath α χ row Φ n s N i j (t + 1) k r Z =
            integralUpdate (bgRhs α χ row Φ n s N i j t Z k) (Z k) r := by
        intro Z
        simp only [backgroundPath, dif_neg hnot]
        rfl
      intro Z l z z'
      let Z1 : Config N := Function.update Z l z
      let Z2 : Config N := Function.update Z l z'
      let Bt : ℝ := bgLip Lq M t
      have hBt0 : 0 ≤ Bt := bgLip_nonneg hLq0 hM0 t
      let δ : ℝ := ‖z - z'‖
      have hδ0 : 0 ≤ δ := norm_nonneg _
      have hD0 : 0 ≤ 2 * Lq * Bt := by positivity
      have hz0 : ‖Z1 k - Z2 k‖ ≤ δ := by
        by_cases hlk : l = k
        · subst hlk
          have h1 : Function.update Z l z l = z := by simp
          have h2 : Function.update Z l z' l = z' := by simp
          simp only [Z1, Z2, h1, h2, δ]
          rfl
        · have h1 : Z1 k = Z k := by
            dsimp [Z1]
            exact Function.update_of_ne (a := k) (a' := l) (Ne.symm hlk) z Z
          have h2 : Z2 k = Z k := by
            dsimp [Z2]
            exact Function.update_of_ne (a := k) (a' := l) (Ne.symm hlk) z' Z
          simp only [h1, h2, sub_self, norm_zero, δ]
          exact hδ0
      have hrhs : ∀ q ∈ Set.Icc (0 : ℝ) r,
          ‖bgRhs α χ row Φ n s N i j t Z1 k q -
            bgRhs α χ row Φ n s N i j t Z2 k q‖ ≤ (2 * Lq * Bt) * δ := by
        intro q hq
        have hqH : q ∈ Set.Icc (0 : ℝ) (signH row N) := ⟨hq.1, le_trans hq.2 hr.2⟩
        let lval : ℝ := if t + 1 = n then signBPrime row N else signB row N
        have hlvaldisj : lval = signB row N ∨ lval = signBPrime row N := by
          dsimp [lval]; split_ifs <;> simp
        have hQ := hLq lval hlvaldisj
        have hterm : ∀ p' ∈ (predictionIndexSet i j).erase k,
            ‖(fun p : Phase => predictionQ α χ row N lval p.1 p.2)
                (backgroundPath α χ row Φ n s N i j t k q Z1 -
                  backgroundPath α χ row Φ n s N i j t p' q Z1) -
              (fun p : Phase => predictionQ α χ row N lval p.1 p.2)
                (backgroundPath α χ row Φ n s N i j t k q Z2 -
                  backgroundPath α χ row Φ n s N i j t p' q Z2)‖ ≤
              (2 * Lq * Bt) * δ := by
          intro p' hp'
          have hkdiff : ‖backgroundPath α χ row Φ n s N i j t k q Z1 -
              backgroundPath α χ row Φ n s N i j t k q Z2‖ ≤ Bt * δ := by
            have := ih k q hqH Z l z z'
            simpa [Z1, Z2, Bt, δ] using this
          have hpdiff : ‖backgroundPath α χ row Φ n s N i j t p' q Z1 -
              backgroundPath α χ row Φ n s N i j t p' q Z2‖ ≤ Bt * δ := by
            have := ih p' q hqH Z l z z'
            simpa [Z1, Z2, Bt, δ] using this
          have hsubdiff : ‖(backgroundPath α χ row Φ n s N i j t k q Z1 -
                backgroundPath α χ row Φ n s N i j t p' q Z1) -
              (backgroundPath α χ row Φ n s N i j t k q Z2 -
                backgroundPath α χ row Φ n s N i j t p' q Z2)‖ ≤ 2 * Bt * δ := by
            have heq : (backgroundPath α χ row Φ n s N i j t k q Z1 -
                  backgroundPath α χ row Φ n s N i j t p' q Z1) -
                (backgroundPath α χ row Φ n s N i j t k q Z2 -
                  backgroundPath α χ row Φ n s N i j t p' q Z2) =
                (backgroundPath α χ row Φ n s N i j t k q Z1 -
                  backgroundPath α χ row Φ n s N i j t k q Z2) -
                (backgroundPath α χ row Φ n s N i j t p' q Z1 -
                  backgroundPath α χ row Φ n s N i j t p' q Z2) := by abel
            rw [heq]
            calc ‖(backgroundPath α χ row Φ n s N i j t k q Z1 -
                  backgroundPath α χ row Φ n s N i j t k q Z2) -
                (backgroundPath α χ row Φ n s N i j t p' q Z1 -
                  backgroundPath α χ row Φ n s N i j t p' q Z2)‖
                ≤ ‖backgroundPath α χ row Φ n s N i j t k q Z1 -
                    backgroundPath α χ row Φ n s N i j t k q Z2‖ +
                  ‖backgroundPath α χ row Φ n s N i j t p' q Z1 -
                    backgroundPath α χ row Φ n s N i j t p' q Z2‖ := norm_sub_le _ _
              _ ≤ Bt * δ + Bt * δ := add_le_add hkdiff hpdiff
              _ = 2 * Bt * δ := by ring
          calc ‖(fun p : Phase => predictionQ α χ row N lval p.1 p.2)
                (backgroundPath α χ row Φ n s N i j t k q Z1 -
                  backgroundPath α χ row Φ n s N i j t p' q Z1) -
              (fun p : Phase => predictionQ α χ row N lval p.1 p.2)
                (backgroundPath α χ row Φ n s N i j t k q Z2 -
                  backgroundPath α χ row Φ n s N i j t p' q Z2)‖
              ≤ Lq * ‖(backgroundPath α χ row Φ n s N i j t k q Z1 -
                  backgroundPath α χ row Φ n s N i j t p' q Z1) -
                (backgroundPath α χ row Φ n s N i j t k q Z2 -
                  backgroundPath α χ row Φ n s N i j t p' q Z2)‖ := hQ _ _
            _ ≤ Lq * (2 * Bt * δ) := mul_le_mul_of_nonneg_left hsubdiff hLq0
            _ = (2 * Lq * Bt) * δ := by ring
        have hsum_le : ‖∑ p' ∈ (predictionIndexSet i j).erase k,
              ((fun p : Phase => predictionQ α χ row N lval p.1 p.2)
                (backgroundPath α χ row Φ n s N i j t k q Z1 -
                  backgroundPath α χ row Φ n s N i j t p' q Z1) -
              (fun p : Phase => predictionQ α χ row N lval p.1 p.2)
                (backgroundPath α χ row Φ n s N i j t k q Z2 -
                  backgroundPath α χ row Φ n s N i j t p' q Z2))‖ ≤
            (N : ℝ) * ((2 * Lq * Bt) * δ) := by
          calc ‖∑ p' ∈ (predictionIndexSet i j).erase k, _‖
              ≤ ∑ p' ∈ (predictionIndexSet i j).erase k, _ := norm_sum_le _ _
            _ ≤ ∑ _p' ∈ (predictionIndexSet i j).erase k, (2 * Lq * Bt) * δ :=
                Finset.sum_le_sum hterm
            _ = (((predictionIndexSet i j).erase k).card : ℝ) * ((2 * Lq * Bt) * δ) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (N : ℝ) * ((2 * Lq * Bt) * δ) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                have hcard : (((predictionIndexSet i j).erase k).card : ℝ) ≤ (N : ℝ) := by
                  exact_mod_cast (by simpa using
                    Finset.card_le_univ ((predictionIndexSet i j).erase k))
                exact hcard
        have hNpos : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt hN)
        have hNinv0 : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr hNpos.le
        unfold bgRhs
        change ‖(N : ℝ)⁻¹ • (∑ p' ∈ (predictionIndexSet i j).erase k,
              (fun p : Phase => predictionQ α χ row N lval p.1 p.2)
                (backgroundPath α χ row Φ n s N i j t k q Z1 -
                  backgroundPath α χ row Φ n s N i j t p' q Z1)) -
            (N : ℝ)⁻¹ • (∑ p' ∈ (predictionIndexSet i j).erase k,
              (fun p : Phase => predictionQ α χ row N lval p.1 p.2)
                (backgroundPath α χ row Φ n s N i j t k q Z2 -
                  backgroundPath α χ row Φ n s N i j t p' q Z2))‖ ≤
            (2 * Lq * Bt) * δ
        rw [← smul_sub, ← Finset.sum_sub_distrib]
        have hgoal2 : ‖(∑ p' ∈ (predictionIndexSet i j).erase k,
              ((fun p : Phase => predictionQ α χ row N lval p.1 p.2)
                (backgroundPath α χ row Φ n s N i j t k q Z1 -
                  backgroundPath α χ row Φ n s N i j t p' q Z1) -
              (fun p : Phase => predictionQ α χ row N lval p.1 p.2)
                (backgroundPath α χ row Φ n s N i j t k q Z2 -
                  backgroundPath α χ row Φ n s N i j t p' q Z2)))‖ ≤
            (N : ℝ) * ((2 * Lq * Bt) * δ) := hsum_le
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hNinv0]
        have hmul := mul_le_mul_of_nonneg_left hsum_le hNinv0
        calc (N : ℝ)⁻¹ * ‖∑ p' ∈ (predictionIndexSet i j).erase k, _‖
            ≤ (N : ℝ)⁻¹ * ((N : ℝ) * ((2 * Lq * Bt) * δ)) := hmul
          _ = (2 * Lq * Bt) * δ := by field_simp [hNpos.ne']
      have hcont1 : ContinuousOn
          (fun q => bgRhs α χ row Φ n s N i j t Z1 k q) (Set.Icc (0 : ℝ) r) :=
        continuousOn_bgRhs (α := α) (T := T) (f := f) hΦ hχ hrow hN hs hT.le
          n i j t k Z1 hr
      have hcont2 : ContinuousOn
          (fun q => bgRhs α χ row Φ n s N i j t Z2 k q) (Set.Icc (0 : ℝ) r) :=
        continuousOn_bgRhs (α := α) (T := T) (f := f) hΦ hχ hrow hN hs hT.le
          n i j t k Z2 hr
      have hmain := norm_integralUpdate_sub_le (rhs1 := bgRhs α χ row Φ n s N i j t Z1 k)
        (rhs2 := bgRhs α χ row Φ n s N i j t Z2 k) (z1 := Z1 k) (z2 := Z2 k)
        hr0 hr1 hD0 hδ0 hcont1 hcont2 hz0 hrhs
      have hgoal : ‖backgroundPath α χ row Φ n s N i j (t + 1) k r Z1 -
          backgroundPath α χ row Φ n s N i j (t + 1) k r Z2‖ =
          ‖integralUpdate (bgRhs α χ row Φ n s N i j t Z1 k) (Z1 k) r -
            integralUpdate (bgRhs α χ row Φ n s N i j t Z2 k) (Z2 k) r‖ := by
        rw [hfunZ Z1, hfunZ Z2]
      dsimp only [Z1, Z2] at hgoal ⊢
      calc ‖backgroundPath α χ row Φ n s N i j (t + 1) k r (Function.update Z l z) -
            backgroundPath α χ row Φ n s N i j (t + 1) k r (Function.update Z l z')‖
          = ‖integralUpdate (bgRhs α χ row Φ n s N i j t (Function.update Z l z) k)
                ((Function.update Z l z) k) r -
              integralUpdate (bgRhs α χ row Φ n s N i j t (Function.update Z l z') k)
                ((Function.update Z l z') k) r‖ := hgoal
        _ ≤ (2 + 2 * Lq * Bt) * δ := hmain
        _ ≤ bgLip Lq M (t + 1) * ‖z - z'‖ := by
            have hle : 2 + 2 * Lq * Bt ≤ bgLip Lq M (t + 1) := le_max_right _ _
            simpa [δ, Bt] using mul_le_mul_of_nonneg_right hle hδ0

noncomputable def bgAdj (Lq B M : ℝ) : ℕ → ℝ
  | 0 => M
  | t + 1 => 2 + Lq * (bgAdj Lq B M t + B)

lemma bgAdj_nonneg {Lq B M : ℝ} (hLq0 : 0 ≤ Lq) (hB0 : 0 ≤ B) (hM0 : 0 ≤ M) :
    ∀ t : ℕ, 0 ≤ bgAdj Lq B M t
  | 0 => hM0
  | t + 1 => by
      unfold bgAdj
      have ih := bgAdj_nonneg hLq0 hB0 hM0 t
      positivity

theorem m1_coordLip_testedPath
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    {Φ : ℝ → ℝ → Phase → Phase}
    (hT : 0 < T) (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (n : ℕ) (i j : Fin N)
    {Lq M : ℝ} (hLq0 : 0 ≤ Lq) (hM0 : 0 ≤ M)
    (hM : ∀ r ∈ profileTimeInterval T, ∀ z z' : Phase,
      dist (Φ r s z) (Φ r s z') ≤ M * dist z z')
    (hLq : ∀ (lval : ℝ), (lval = signB row N ∨ lval = signBPrime row N) →
      ∀ p q : Phase,
        ‖(fun p : Phase => predictionQ α χ row N lval p.1 p.2) p -
          (fun p : Phase => predictionQ α χ row N lval p.1 p.2) q‖ ≤ Lq * ‖p - q‖)
    {B : ℝ} (hB0 : 0 ≤ B)
    (hbg : ∀ k, ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
      CoordLip (fun Z : Config N => backgroundPath α χ row Φ n s N i j n k r Z) B) :
    ∀ (start : Fin N) (t : ℕ), ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
      CoordLip (fun Z : Config N => testedPath α χ row Φ n s N i j start t r Z)
        (bgAdj Lq B M t) := by
  intro start t
  induction t with
  | zero =>
    intro r hr
    have hr1 : r ≤ 1 := le_trans hr.2 (signH_le_one'' row hrow hN)
    have h := m1_coordLip_independentPath (α := α) (T := T) (f := f) hT hΦ hs hM0 hM start ⟨hr.1, hr1⟩
    have hfun : (fun Z : Config N => testedPath α χ row Φ n s N i j start 0 r Z) =
        fun Z : Config N => independentPath Φ s r (Z start) := by
      funext Z; simp [testedPath]
    intro Z l z z'
    have h' := h Z l z z'
    rw [hfun]
    exact h'
  | succ t ih =>
    intro r hr
    have hr0 : 0 ≤ r := hr.1
    have hr1 : r ≤ 1 := le_trans hr.2 (signH_le_one'' row hrow hN)
    have hfunZ : ∀ Z : Config N,
        testedPath α χ row Φ n s N i j start (t + 1) r Z =
          integralUpdate (testedRhs α χ row Φ n s N i j start t Z) (Z start) r := by
      intro Z
      simp only [testedPath]
      rfl
    intro Z l z z'
    let Z1 : Config N := Function.update Z l z
    let Z2 : Config N := Function.update Z l z'
    let Tt : ℝ := bgAdj Lq B M t
    have hTt0 : 0 ≤ Tt := bgAdj_nonneg hLq0 hB0 hM0 t
    let δ : ℝ := ‖z - z'‖
    have hδ0 : 0 ≤ δ := norm_nonneg _
    have hD0 : 0 ≤ Lq * (Tt + B) := by positivity
    have hz0 : ‖Z1 start - Z2 start‖ ≤ δ := by
      by_cases hls : l = start
      · subst hls
        have h1 : Function.update Z l z l = z := by simp
        have h2 : Function.update Z l z' l = z' := by simp
        simp only [Z1, Z2, h1, h2, δ]
        rfl
      · have h1 : Z1 start = Z start := by
          dsimp [Z1]
          exact Function.update_of_ne (a := start) (a' := l) (Ne.symm hls) z Z
        have h2 : Z2 start = Z start := by
          dsimp [Z2]
          exact Function.update_of_ne (a := start) (a' := l) (Ne.symm hls) z' Z
        simp only [h1, h2, sub_self, norm_zero, δ]
        exact hδ0
    have hrhs : ∀ q ∈ Set.Icc (0 : ℝ) r,
        ‖testedRhs α χ row Φ n s N i j start t Z1 q -
          testedRhs α χ row Φ n s N i j start t Z2 q‖ ≤
            (Lq * (Tt + B)) * δ := by
      intro q hq
      have hqH : q ∈ Set.Icc (0 : ℝ) (signH row N) := ⟨hq.1, le_trans hq.2 hr.2⟩
      have hQ := hLq (signB row N) (Or.inl rfl)
      have hterm : ∀ k ∈ predictionIndexSet i j,
          ‖(fun p : Phase => predictionQ α χ row N (signB row N) p.1 p.2)
              (testedPath α χ row Φ n s N i j start t q Z1 -
                backgroundPath α χ row Φ n s N i j n k q Z1) -
            (fun p : Phase => predictionQ α χ row N (signB row N) p.1 p.2)
              (testedPath α χ row Φ n s N i j start t q Z2 -
                backgroundPath α χ row Φ n s N i j n k q Z2)‖ ≤
            (Lq * (Tt + B)) * δ := by
        intro k hk
        have hTdiff : ‖testedPath α χ row Φ n s N i j start t q Z1 -
            testedPath α χ row Φ n s N i j start t q Z2‖ ≤ Tt * δ := by
          have := ih q hqH Z l z z'
          simpa [Z1, Z2, Tt, δ] using this
        have hBdiff : ‖backgroundPath α χ row Φ n s N i j n k q Z1 -
            backgroundPath α χ row Φ n s N i j n k q Z2‖ ≤ B * δ := by
          have := hbg k q hqH Z l z z'
          simpa [Z1, Z2, δ] using this
        have hsubdiff : ‖(testedPath α χ row Φ n s N i j start t q Z1 -
              backgroundPath α χ row Φ n s N i j n k q Z1) -
            (testedPath α χ row Φ n s N i j start t q Z2 -
              backgroundPath α χ row Φ n s N i j n k q Z2)‖ ≤ (Tt + B) * δ := by
          have heq : (testedPath α χ row Φ n s N i j start t q Z1 -
                backgroundPath α χ row Φ n s N i j n k q Z1) -
              (testedPath α χ row Φ n s N i j start t q Z2 -
                backgroundPath α χ row Φ n s N i j n k q Z2) =
              (testedPath α χ row Φ n s N i j start t q Z1 -
                testedPath α χ row Φ n s N i j start t q Z2) -
              (backgroundPath α χ row Φ n s N i j n k q Z1 -
                backgroundPath α χ row Φ n s N i j n k q Z2) := by abel
          rw [heq]
          calc ‖(testedPath α χ row Φ n s N i j start t q Z1 -
                testedPath α χ row Φ n s N i j start t q Z2) -
              (backgroundPath α χ row Φ n s N i j n k q Z1 -
                backgroundPath α χ row Φ n s N i j n k q Z2)‖
              ≤ ‖testedPath α χ row Φ n s N i j start t q Z1 -
                  testedPath α χ row Φ n s N i j start t q Z2‖ +
                ‖backgroundPath α χ row Φ n s N i j n k q Z1 -
                  backgroundPath α χ row Φ n s N i j n k q Z2‖ := norm_sub_le _ _
            _ ≤ Tt * δ + B * δ := add_le_add hTdiff hBdiff
            _ = (Tt + B) * δ := by ring
        calc ‖(fun p : Phase => predictionQ α χ row N (signB row N) p.1 p.2)
              (testedPath α χ row Φ n s N i j start t q Z1 -
                backgroundPath α χ row Φ n s N i j n k q Z1) -
            (fun p : Phase => predictionQ α χ row N (signB row N) p.1 p.2)
              (testedPath α χ row Φ n s N i j start t q Z2 -
                backgroundPath α χ row Φ n s N i j n k q Z2)‖
            ≤ Lq * ‖(testedPath α χ row Φ n s N i j start t q Z1 -
                backgroundPath α χ row Φ n s N i j n k q Z1) -
              (testedPath α χ row Φ n s N i j start t q Z2 -
                backgroundPath α χ row Φ n s N i j n k q Z2)‖ := hQ _ _
          _ ≤ Lq * ((Tt + B) * δ) := mul_le_mul_of_nonneg_left hsubdiff hLq0
          _ = (Lq * (Tt + B)) * δ := by ring
      have hsum_le : ‖∑ k ∈ predictionIndexSet i j,
            ((fun p : Phase => predictionQ α χ row N (signB row N) p.1 p.2)
              (testedPath α χ row Φ n s N i j start t q Z1 -
                backgroundPath α χ row Φ n s N i j n k q Z1) -
            (fun p : Phase => predictionQ α χ row N (signB row N) p.1 p.2)
              (testedPath α χ row Φ n s N i j start t q Z2 -
                backgroundPath α χ row Φ n s N i j n k q Z2))‖ ≤
          (N : ℝ) * ((Lq * (Tt + B)) * δ) := by
        calc ‖∑ k ∈ predictionIndexSet i j, _‖
            ≤ ∑ k ∈ predictionIndexSet i j, _ := norm_sum_le _ _
          _ ≤ ∑ _k ∈ predictionIndexSet i j, (Lq * (Tt + B)) * δ :=
              Finset.sum_le_sum hterm
          _ = ((predictionIndexSet i j).card : ℝ) * ((Lq * (Tt + B)) * δ) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (N : ℝ) * ((Lq * (Tt + B)) * δ) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              have hcard : ((predictionIndexSet i j).card : ℝ) ≤ (N : ℝ) := by
                exact_mod_cast (by simpa using Finset.card_le_univ (predictionIndexSet i j))
              exact hcard
      have hNpos : (0 : ℝ) < N := by exact_mod_cast (Nat.zero_lt_of_lt hN)
      have hNinv0 : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr hNpos.le
      unfold testedRhs
      change ‖(N : ℝ)⁻¹ • (∑ k ∈ predictionIndexSet i j,
            (fun p : Phase => predictionQ α χ row N (signB row N) p.1 p.2)
              (testedPath α χ row Φ n s N i j start t q Z1 -
                backgroundPath α χ row Φ n s N i j n k q Z1)) -
          (N : ℝ)⁻¹ • (∑ k ∈ predictionIndexSet i j,
            (fun p : Phase => predictionQ α χ row N (signB row N) p.1 p.2)
              (testedPath α χ row Φ n s N i j start t q Z2 -
                backgroundPath α χ row Φ n s N i j n k q Z2))‖ ≤
          (Lq * (Tt + B)) * δ
      rw [← smul_sub, ← Finset.sum_sub_distrib]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hNinv0]
      have hmul := mul_le_mul_of_nonneg_left hsum_le hNinv0
      calc (N : ℝ)⁻¹ * ‖∑ k ∈ predictionIndexSet i j, _‖
          ≤ (N : ℝ)⁻¹ * ((N : ℝ) * ((Lq * (Tt + B)) * δ)) := hmul
        _ = (Lq * (Tt + B)) * δ := by field_simp [hNpos.ne']
    have hcont1 : ContinuousOn
        (fun q => testedRhs α χ row Φ n s N i j start t Z1 q) (Set.Icc (0 : ℝ) r) :=
      continuousOn_testedRhs (α := α) (T := T) (f := f) hΦ hχ hrow hN hs hT.le
        n i j start t Z1 hr
    have hcont2 : ContinuousOn
        (fun q => testedRhs α χ row Φ n s N i j start t Z2 q) (Set.Icc (0 : ℝ) r) :=
      continuousOn_testedRhs (α := α) (T := T) (f := f) hΦ hχ hrow hN hs hT.le
        n i j start t Z2 hr
    have hmain := norm_integralUpdate_sub_le (rhs1 := testedRhs α χ row Φ n s N i j start t Z1)
      (rhs2 := testedRhs α χ row Φ n s N i j start t Z2) (z1 := Z1 start) (z2 := Z2 start)
      hr0 hr1 hD0 hδ0 hcont1 hcont2 hz0 hrhs
    have hgoal : ‖testedPath α χ row Φ n s N i j start (t + 1) r Z1 -
        testedPath α χ row Φ n s N i j start (t + 1) r Z2‖ =
        ‖integralUpdate (testedRhs α χ row Φ n s N i j start t Z1) (Z1 start) r -
          integralUpdate (testedRhs α χ row Φ n s N i j start t Z2) (Z2 start) r‖ := by
      rw [hfunZ Z1, hfunZ Z2]
    dsimp only [Z1, Z2] at hgoal ⊢
    calc ‖testedPath α χ row Φ n s N i j start (t + 1) r (Function.update Z l z) -
          testedPath α χ row Φ n s N i j start (t + 1) r (Function.update Z l z')‖
        = ‖integralUpdate (testedRhs α χ row Φ n s N i j start t (Function.update Z l z))
              ((Function.update Z l z) start) r -
            integralUpdate (testedRhs α χ row Φ n s N i j start t (Function.update Z l z'))
              ((Function.update Z l z') start) r‖ := hgoal
      _ ≤ (2 + Lq * (Tt + B)) * δ := hmain
      _ = bgAdj Lq B M (t + 1) * ‖z - z'‖ := by
          simp [bgAdj, Tt, δ]

end RieszChaos.ProofsB.CutM1
