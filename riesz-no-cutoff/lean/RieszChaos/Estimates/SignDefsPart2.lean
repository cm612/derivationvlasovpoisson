module

public import RieszChaos.Estimates.SignDefsPart1

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace Matrix BigOperators

namespace RieszChaos
open scoped BigOperators

noncomputable def independentPath (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (u : ℝ) (z : Phase) : Phase :=
  Φ (s + u) s z

def predictionIndexSet {N : ℕ} (i j : Fin N) : Finset (Fin N) :=
  (Finset.univ.erase i).erase j

@[simp] lemma mem_predictionIndexSet {N : ℕ} {i j k : Fin N} :
    k ∈ predictionIndexSet i j ↔ k ≠ i ∧ k ≠ j := by
  simp [predictionIndexSet, and_comm]

structure IndependentVlasovFlow (α T : ℝ) (f : ℝ → Phase → ℝ) where
  Φ : ℝ → ℝ → Phase → Phase
  characteristic : IsVlasovCharacteristicFamily α T f Φ
  measurable : Measurable (fun p : (ℝ × ℝ) × Phase => Φ p.1.1 p.1.2 p.2)

noncomputable def backgroundPath (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow)
    (Φ : ℝ → ℝ → Phase → Phase) (n : ℕ) (s : ℝ) (N : ℕ) (i j : Fin N) :
    ℕ → Fin N → ℝ → Config N → Phase
  | 0, k, u, Z => independentPath Φ s u (Z k)
  | t + 1, k, u, Z =>
      if _hk : k = i ∨ k = j then independentPath Φ s u (Z k)
      else
        integralUpdate
          (fun r => ((N : ℝ)⁻¹) • ∑ p' ∈ (predictionIndexSet i j).erase k,
            predictionQ α χ row N (if t + 1 = n then signBPrime row N else signB row N)
              (position (backgroundPath α χ row Φ n s N i j t k r Z -
                backgroundPath α χ row Φ n s N i j t p' r Z))
              (velocity (backgroundPath α χ row Φ n s N i j t k r Z -
                backgroundPath α χ row Φ n s N i j t p' r Z)))
          (Z k) u

noncomputable def testedPath (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow)
    (Φ : ℝ → ℝ → Phase → Phase) (n : ℕ) (s : ℝ) (N : ℕ) (i j start : Fin N) :
    ℕ → ℝ → Config N → Phase
  | 0, u, Z => independentPath Φ s u (Z start)
  | t + 1, u, Z =>
      integralUpdate
        (fun r => ((N : ℝ)⁻¹) • ∑ k ∈ predictionIndexSet i j,
          predictionQ α χ row N (signB row N)
            (position (testedPath α χ row Φ n s N i j start t r Z -
              backgroundPath α χ row Φ n s N i j n k r Z))
            (velocity (testedPath α χ row Φ n s N i j start t r Z -
              backgroundPath α χ row Φ n s N i j n k r Z)))
        (Z start) u

noncomputable def predictedPath (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow)
    (Φ : ℝ → ℝ → Phase → Phase) (n : ℕ) (s : ℝ) (N : ℕ) (i j k : Fin N) (u : ℝ)
    (Z : Config N) : Phase :=
  if hij : i ≠ j then
    if hki : k = i then
      testedPath α χ row Φ n s N i j i n u Z
    else if hkj : k = j then
      testedPath α χ row Φ n s N i j j n u Z
    else
      backgroundPath α χ row Φ n s N i j n k u Z
  else
    independentPath Φ s u (Z k)



lemma integralUpdate_zero (rhs : ℝ → Pos) (z0 : Phase) :
    integralUpdate rhs z0 0 = z0 := by
  rcases z0 with ⟨x, v⟩
  simp [integralUpdate, position, velocity]

lemma integralUpdate_congr {rhs₁ rhs₂ : ℝ → Pos} {z₁ z₂ : Phase} {u : ℝ}
    (hz : z₁ = z₂) (hr : ∀ r, rhs₁ r = rhs₂ r) :
    integralUpdate rhs₁ z₁ u = integralUpdate rhs₂ z₂ u := by
  subst hz
  simp only [integralUpdate, hr]

lemma backgroundPath_zero {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    (χ : ℝ → ℝ) (row : ScalesRow) (n : ℕ) (N : ℕ) (i j : Fin N) :
    ∀ t k Z, backgroundPath α χ row Φ n s N i j t k 0 Z = Z k := by
  intro t
  induction t with
  | zero =>
    intro k Z
    simp [backgroundPath, independentPath, hΦ.identity s hs (Z k)]
  | succ t ih =>
    intro k Z
    by_cases hk : k = i ∨ k = j
    · simp [backgroundPath, hk, independentPath, hΦ.identity s hs (Z k)]
    · simp [backgroundPath, hk, integralUpdate_zero]

lemma testedPath_zero {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    (χ : ℝ → ℝ) (row : ScalesRow) (n : ℕ) (N : ℕ) (i j start : Fin N) :
    ∀ t Z, testedPath α χ row Φ n s N i j start t 0 Z = Z start := by
  intro t
  induction t with
  | zero =>
    intro Z
    simp [testedPath, independentPath, hΦ.identity s hs (Z start)]
  | succ t ih =>
    intro Z
    simp [testedPath, integralUpdate_zero]

lemma predictedPath_zero {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovCharacteristicFamily α T f Φ) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    (χ : ℝ → ℝ) (row : ScalesRow) (n : ℕ) (N : ℕ) (i j k : Fin N) (Z : Config N) :
    predictedPath α χ row Φ n s N i j k 0 Z = Z k := by
  unfold predictedPath
  by_cases hij : i ≠ j
  · simp only [dif_pos hij]
    by_cases hki : k = i
    · simp only [dif_pos hki]
      simpa [hki] using testedPath_zero hΦ hs χ row n N i j i n Z
    · simp only [dif_neg hki]
      by_cases hkj : k = j
      · simp only [dif_pos hkj]
        simpa [hkj] using testedPath_zero hΦ hs χ row n N i j j n Z
      · simp only [dif_neg hkj]
        exact backgroundPath_zero hΦ hs χ row n N i j n k Z
  · simp only [dif_neg hij]
    simp [independentPath, hΦ.identity s hs (Z k)]



lemma measurable_independentPath {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : Measurable (fun p : (ℝ × ℝ) × Phase => Φ p.1.1 p.1.2 p.2))
    (s : ℝ) (N : ℕ) (k : Fin N) :
    Measurable (fun p : ℝ × Config N => independentPath Φ s p.1 (p.2 k)) := by
  have hu : Measurable (fun p : ℝ × Config N => (s + p.1, s)) :=
    (measurable_const.add measurable_fst).prodMk measurable_const
  have hz : Measurable (fun p : ℝ × Config N => p.2 k) :=
    (measurable_pi_apply k).comp measurable_snd
  exact hΦ.comp (hu.prodMk hz)

lemma measurable_backgroundPath {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : Measurable (fun p : (ℝ × ℝ) × Phase => Φ p.1.1 p.1.2 p.2))
    (n : ℕ) (s : ℝ) (N : ℕ) (i j : Fin N) :
    ∀ t (k : Fin N), Measurable (fun p : ℝ × Config N =>
      backgroundPath α χ row Φ n s N i j t k p.1 p.2) := by
  intro t
  induction t with
  | zero =>
    intro k
    simpa [backgroundPath] using measurable_independentPath hΦ s N k
  | succ t ih =>
    intro k
    by_cases hk : k = i ∨ k = j
    · have : (fun p : ℝ × Config N =>
          backgroundPath α χ row Φ n s N i j (t + 1) k p.1 p.2) =
          fun p : ℝ × Config N => independentPath Φ s p.1 (p.2 k) := by
        funext p
        simp [backgroundPath, hk]
      rw [this]
      exact measurable_independentPath hΦ s N k
    · have hfun : (fun p : ℝ × Config N =>
          backgroundPath α χ row Φ n s N i j (t + 1) k p.1 p.2) =
          fun p : ℝ × Config N =>
            integralUpdate
              (fun r => ((N : ℝ)⁻¹) • ∑ p' ∈ (predictionIndexSet i j).erase k,
                predictionQ α χ row N
                  (if t + 1 = n then signBPrime row N else signB row N)
                  (position (backgroundPath α χ row Φ n s N i j t k r p.2 -
                    backgroundPath α χ row Φ n s N i j t p' r p.2))
                  (velocity (backgroundPath α χ row Φ n s N i j t k r p.2 -
                    backgroundPath α χ row Φ n s N i j t p' r p.2)))
              (p.2 k) p.1 := by
        funext p
        simp [backgroundPath, hk]
      rw [hfun]
      have hRhs : Measurable (fun p : ℝ × Config N =>
          ((N : ℝ)⁻¹) • ∑ p' ∈ (predictionIndexSet i j).erase k,
            predictionQ α χ row N
              (if t + 1 = n then signBPrime row N else signB row N)
              (position (backgroundPath α χ row Φ n s N i j t k p.1 p.2 -
                backgroundPath α χ row Φ n s N i j t p' p.1 p.2))
              (velocity (backgroundPath α χ row Φ n s N i j t k p.1 p.2 -
                backgroundPath α χ row Φ n s N i j t p' p.1 p.2))) := by
        refine Measurable.const_smul ?_ ((N : ℝ)⁻¹)
        refine Finset.measurable_sum _ ?_
        intro p' hp'
        have hkmeas : Measurable (fun p : ℝ × Config N =>
            backgroundPath α χ row Φ n s N i j t k p.1 p.2) := ih k
        have hp'meas : Measurable (fun p : ℝ × Config N =>
            backgroundPath α χ row Φ n s N i j t p' p.1 p.2) := ih p'
        have hdiff : Measurable (fun p : ℝ × Config N =>
            backgroundPath α χ row Φ n s N i j t k p.1 p.2 -
              backgroundPath α χ row Φ n s N i j t p' p.1 p.2) :=
          hkmeas.sub hp'meas
        have hpos : Measurable (fun p : ℝ × Config N =>
            position (backgroundPath α χ row Φ n s N i j t k p.1 p.2 -
              backgroundPath α χ row Φ n s N i j t p' p.1 p.2)) :=
          measurable_fst.comp hdiff
        have hvel : Measurable (fun p : ℝ × Config N =>
            velocity (backgroundPath α χ row Φ n s N i j t k p.1 p.2 -
              backgroundPath α χ row Φ n s N i j t p' p.1 p.2)) :=
          measurable_snd.comp hdiff
        exact (measurable_predictionQ hχ row N _).comp (hpos.prodMk hvel)
      exact measurable_integralUpdate
        (fun r x => ((N : ℝ)⁻¹) • ∑ p' ∈ (predictionIndexSet i j).erase k,
          predictionQ α χ row N
            (if t + 1 = n then signBPrime row N else signB row N)
            (position (backgroundPath α χ row Φ n s N i j t k r x -
              backgroundPath α χ row Φ n s N i j t p' r x))
            (velocity (backgroundPath α χ row Φ n s N i j t k r x -
              backgroundPath α χ row Φ n s N i j t p' r x)))
        (by simpa [Function.uncurry] using hRhs) (fun Z : Config N => Z k) (measurable_pi_apply k)

lemma measurable_testedPath {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : Measurable (fun p : (ℝ × ℝ) × Phase => Φ p.1.1 p.1.2 p.2))
    (n : ℕ) (s : ℝ) (N : ℕ) (i j start : Fin N) :
    ∀ t, Measurable (fun p : ℝ × Config N =>
      testedPath α χ row Φ n s N i j start t p.1 p.2) := by
  intro t
  induction t with
  | zero =>
    simpa [testedPath] using measurable_independentPath hΦ s N start
  | succ t ih =>
    have hfun : (fun p : ℝ × Config N =>
        testedPath α χ row Φ n s N i j start (t + 1) p.1 p.2) =
        fun p : ℝ × Config N =>
          integralUpdate
            (fun r => ((N : ℝ)⁻¹) • ∑ k ∈ predictionIndexSet i j,
              predictionQ α χ row N (signB row N)
                (position (testedPath α χ row Φ n s N i j start t r p.2 -
                  backgroundPath α χ row Φ n s N i j n k r p.2))
                (velocity (testedPath α χ row Φ n s N i j start t r p.2 -
                  backgroundPath α χ row Φ n s N i j n k r p.2)))
            (p.2 start) p.1 := by
      funext p
      simp [testedPath]
    rw [hfun]
    have hbg : ∀ k : Fin N, Measurable (fun p : ℝ × Config N =>
        backgroundPath α χ row Φ n s N i j n k p.1 p.2) :=
      measurable_backgroundPath hχ row hΦ n s N i j n
    have hRhs : Measurable (fun p : ℝ × Config N =>
        ((N : ℝ)⁻¹) • ∑ k ∈ predictionIndexSet i j,
          predictionQ α χ row N (signB row N)
            (position (testedPath α χ row Φ n s N i j start t p.1 p.2 -
              backgroundPath α χ row Φ n s N i j n k p.1 p.2))
            (velocity (testedPath α χ row Φ n s N i j start t p.1 p.2 -
              backgroundPath α χ row Φ n s N i j n k p.1 p.2))) := by
      refine Measurable.const_smul ?_ ((N : ℝ)⁻¹)
      refine Finset.measurable_sum _ ?_
      intro k hk
      have hdiff : Measurable (fun p : ℝ × Config N =>
          testedPath α χ row Φ n s N i j start t p.1 p.2 -
            backgroundPath α χ row Φ n s N i j n k p.1 p.2) :=
        ih.sub (hbg k)
      have hpos : Measurable (fun p : ℝ × Config N =>
          position (testedPath α χ row Φ n s N i j start t p.1 p.2 -
            backgroundPath α χ row Φ n s N i j n k p.1 p.2)) :=
        measurable_fst.comp hdiff
      have hvel : Measurable (fun p : ℝ × Config N =>
          velocity (testedPath α χ row Φ n s N i j start t p.1 p.2 -
            backgroundPath α χ row Φ n s N i j n k p.1 p.2)) :=
        measurable_snd.comp hdiff
      exact (measurable_predictionQ hχ row N _).comp (hpos.prodMk hvel)
    exact measurable_integralUpdate
      (fun r x => ((N : ℝ)⁻¹) • ∑ k ∈ predictionIndexSet i j,
        predictionQ α χ row N (signB row N)
          (position (testedPath α χ row Φ n s N i j start t r x -
            backgroundPath α χ row Φ n s N i j n k r x))
          (velocity (testedPath α χ row Φ n s N i j start t r x -
            backgroundPath α χ row Φ n s N i j n k r x)))
      (by simpa [Function.uncurry] using hRhs) (fun Z : Config N => Z start) (measurable_pi_apply start)



lemma measurable_predictedPath {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : Measurable (fun p : (ℝ × ℝ) × Phase => Φ p.1.1 p.1.2 p.2))
    (n : ℕ) (s : ℝ) (N : ℕ) (i j k : Fin N) :
    Measurable (fun p : ℝ × Config N =>
      predictedPath α χ row Φ n s N i j k p.1 p.2) := by
  unfold predictedPath
  by_cases hij : i ≠ j
  · simp only [dif_pos hij]
    by_cases hki : k = i
    · simp only [dif_pos hki]
      simpa [hki] using measurable_testedPath hχ row hΦ n s N i j i n
    · simp only [dif_neg hki]
      by_cases hkj : k = j
      · simp only [dif_pos hkj]
        simpa [hkj] using measurable_testedPath hχ row hΦ n s N i j j n
      · simp only [dif_neg hkj]
        exact measurable_backgroundPath hχ row hΦ n s N i j n k
  · simp only [dif_neg hij]
    exact measurable_independentPath hΦ s N k

lemma backgroundPath_eq_of_agree {α : ℝ} (χ : ℝ → ℝ) (row : ScalesRow)
    {Φ : ℝ → ℝ → Phase → Phase} {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N}
    {Z Z' : Config N} (hI : ∀ k ∈ predictionIndexSet i j, Z k = Z' k) :
    ∀ t (k : Fin N), k ∈ predictionIndexSet i j → ∀ u,
      backgroundPath α χ row Φ n s N i j t k u Z =
        backgroundPath α χ row Φ n s N i j t k u Z' := by
  intro t
  induction t with
  | zero =>
    intro k hk u
    simp [backgroundPath, independentPath, hI k hk]
  | succ t ih =>
    intro k hk u
    have hkij : ¬ (k = i ∨ k = j) := by
      intro h
      rcases h with hki | hkj
      · exact (mem_predictionIndexSet.mp hk).1 hki
      · exact (mem_predictionIndexSet.mp hk).2 hkj
    have hstepZ : backgroundPath α χ row Φ n s N i j (t + 1) k u Z =
        integralUpdate
          (fun r => ((N : ℝ)⁻¹) • ∑ p' ∈ (predictionIndexSet i j).erase k,
            predictionQ α χ row N
              (if t + 1 = n then signBPrime row N else signB row N)
              (position (backgroundPath α χ row Φ n s N i j t k r Z -
                backgroundPath α χ row Φ n s N i j t p' r Z))
              (velocity (backgroundPath α χ row Φ n s N i j t k r Z -
                backgroundPath α χ row Φ n s N i j t p' r Z)))
          (Z k) u := by
      simp [backgroundPath, hkij]
    have hstepZ' : backgroundPath α χ row Φ n s N i j (t + 1) k u Z' =
        integralUpdate
          (fun r => ((N : ℝ)⁻¹) • ∑ p' ∈ (predictionIndexSet i j).erase k,
            predictionQ α χ row N
              (if t + 1 = n then signBPrime row N else signB row N)
              (position (backgroundPath α χ row Φ n s N i j t k r Z' -
                backgroundPath α χ row Φ n s N i j t p' r Z'))
              (velocity (backgroundPath α χ row Φ n s N i j t k r Z' -
                backgroundPath α χ row Φ n s N i j t p' r Z')))
          (Z' k) u := by
      simp [backgroundPath, hkij]
    rw [hstepZ, hstepZ']
    apply integralUpdate_congr (hI k hk)
    intro r
    congr 1
    refine Finset.sum_congr rfl ?_
    intro p' hp'
    have hp'I : p' ∈ predictionIndexSet i j := Finset.mem_of_mem_erase hp'
    have hk_eq := ih k hk r
    have hp_eq := ih p' hp'I r
    simp only [hk_eq, hp_eq]

lemma testedPath_eq_of_agree {α : ℝ} (χ : ℝ → ℝ) (row : ScalesRow)
    {Φ : ℝ → ℝ → Phase → Phase} {n : ℕ} {s : ℝ} {N : ℕ} {i j start : Fin N}
    {Z Z' : Config N} (hstart : Z start = Z' start)
    (hI : ∀ k ∈ predictionIndexSet i j, Z k = Z' k) :
    ∀ t u, testedPath α χ row Φ n s N i j start t u Z =
      testedPath α χ row Φ n s N i j start t u Z' := by
  intro t
  induction t with
  | zero =>
    intro u
    simp [testedPath, independentPath, hstart]
  | succ t ih =>
    intro u
    have hstepZ : testedPath α χ row Φ n s N i j start (t + 1) u Z =
        integralUpdate
          (fun r => ((N : ℝ)⁻¹) • ∑ k ∈ predictionIndexSet i j,
            predictionQ α χ row N (signB row N)
              (position (testedPath α χ row Φ n s N i j start t r Z -
                backgroundPath α χ row Φ n s N i j n k r Z))
              (velocity (testedPath α χ row Φ n s N i j start t r Z -
                backgroundPath α χ row Φ n s N i j n k r Z)))
          (Z start) u := by
      simp [testedPath]
    have hstepZ' : testedPath α χ row Φ n s N i j start (t + 1) u Z' =
        integralUpdate
          (fun r => ((N : ℝ)⁻¹) • ∑ k ∈ predictionIndexSet i j,
            predictionQ α χ row N (signB row N)
              (position (testedPath α χ row Φ n s N i j start t r Z' -
                backgroundPath α χ row Φ n s N i j n k r Z'))
              (velocity (testedPath α χ row Φ n s N i j start t r Z' -
                backgroundPath α χ row Φ n s N i j n k r Z')))
          (Z' start) u := by
      simp [testedPath]
    rw [hstepZ, hstepZ']
    apply integralUpdate_congr hstart
    intro r
    congr 1
    refine Finset.sum_congr rfl ?_
    intro k hk
    have h1 := ih r
    have h2 := backgroundPath_eq_of_agree (α := α) (Φ := Φ) (n := n) (s := s)
      (N := N) (i := i) (j := j) χ row hI n k hk r
    simp only [h1, h2]

lemma predictedPath_left_omission {α : ℝ} {χ : ℝ → ℝ} (row : ScalesRow)
    {Φ : ℝ → ℝ → Phase → Phase} {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N}
    (hij : i ≠ j) {Z Z' : Config N} (hZ : ∀ k, k ≠ j → Z k = Z' k) (u : ℝ) :
    predictedPath α χ row Φ n s N i j i u Z =
      predictedPath α χ row Φ n s N i j i u Z' := by
  have hstep : predictedPath α χ row Φ n s N i j i u Z =
      testedPath α χ row Φ n s N i j i n u Z := by
    simp [predictedPath, hij]
  have hstep' : predictedPath α χ row Φ n s N i j i u Z' =
      testedPath α χ row Φ n s N i j i n u Z' := by
    simp [predictedPath, hij]
  rw [hstep, hstep']
  exact testedPath_eq_of_agree χ row (hZ i hij)
    (fun k hk => hZ k (mem_predictionIndexSet.mp hk).2) n u

lemma predictedPath_right_omission {α : ℝ} {χ : ℝ → ℝ} (row : ScalesRow)
    {Φ : ℝ → ℝ → Phase → Phase} {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N}
    (hij : i ≠ j) {Z Z' : Config N} (hZ : ∀ k, k ≠ i → Z k = Z' k) (u : ℝ) :
    predictedPath α χ row Φ n s N i j j u Z =
      predictedPath α χ row Φ n s N i j j u Z' := by
  have hji : j ≠ i := Ne.symm hij
  have hstep : predictedPath α χ row Φ n s N i j j u Z =
      testedPath α χ row Φ n s N i j j n u Z := by
    simp [predictedPath, hij, hji]
  have hstep' : predictedPath α χ row Φ n s N i j j u Z' =
      testedPath α χ row Φ n s N i j j n u Z' := by
    simp [predictedPath, hij, hji]
  rw [hstep, hstep']
  exact testedPath_eq_of_agree χ row (hZ j hji)
    (fun k hk => hZ k (mem_predictionIndexSet.mp hk).1) n u

/-! ## Predicted multiplier and disjoint blocks -/

/-- The predicted multiplier
`L_{ij}(u) = (ψ_{s+u}(Z_i^*)-ψ_{s+u}(Z_j^*)) · q(X_i^*-X_j^*)
(1-χ(|V_i^*-V_j^*|/w))`, evaluated on the explicit recursive prediction
`predictedPath` with `n` updates. -/
noncomputable def predictionL {α T : ℝ} {f : ℝ → Phase → ℝ}
    (row : ScalesRow) (χ : ℝ → ℝ) (flow : IndependentVlasovFlow α T f) (n : ℕ)
    (s : ℝ) {N : ℕ} (i j : Fin N) (u : ℝ) (Z : Config N) : ℝ :=
  let Zi := predictedPath α χ row flow.Φ n s N i j i u Z
  let Zj := predictedPath α χ row flow.Φ n s N i j j u Z
  ⟪velocityScore f (s + u) Zi - velocityScore f (s + u) Zj,
    predictionForce α χ row N (position Zi - position Zj)⟫_ℝ *
    (1 - χ (‖velocity Zi - velocity Zj‖ / signW row N))

/-- A pair block, or a triple block with a multiplier depending on the
indicated initial marks `z_i,z_k`. -/
inductive SignBlock (N : ℕ) where
  | pair (i j : Fin N) (hij : i ≠ j) : SignBlock N
  | triple (i j k : Fin N) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (Θ : Phase → Phase → ℝ) : SignBlock N

namespace SignBlock

/-- The labels occurring in a block. -/
def indices {N : ℕ} : SignBlock N → Finset (Fin N)
  | pair i j _ => {i, j}
  | triple i j k _ _ _ _ => {i, j, k}

/-- Whether a block is a triple. -/
def isTriple {N : ℕ} : SignBlock N → Bool
  | pair _ _ _ => false
  | triple _ _ _ _ _ _ _ => true

/-- The multiplier of a block (`1` for a pair). -/
def multiplier {N : ℕ} : SignBlock N → Phase → Phase → ℝ
  | pair _ _ _ => fun _ _ => 1
  | triple _ _ _ _ _ _ Θ => Θ

/-- The two indices used by a triple multiplier; pairs have no such indices. -/
def multiplierIndices {N : ℕ} : SignBlock N → Option (Fin N × Fin N)
  | pair _ _ _ => none
  | triple i _ k _ _ _ _ => some (i, k)

/-- Measurability of the block multiplier. -/
def valid {N : ℕ} : SignBlock N → Prop
  | pair _ _ _ => True
  | triple _ _ _ _ _ _ Θ => Measurable (Function.uncurry Θ)

/-- The block multiplier evaluated on a configuration. -/
def multiplierApply {N : ℕ} (b : SignBlock N) (Z : Config N) : ℝ :=
  match b with
  | pair _ _ _ => 1
  | triple i _ k _ _ _ Θ => Θ (Z i) (Z k)

/-- The value `Θ_e L_{i_ej_e}(u_e)` of a block, with the explicit
pair-dependent predicted paths. -/
noncomputable def value {α T : ℝ} {f : ℝ → Phase → ℝ}
    (row : ScalesRow) (χ : ℝ → ℝ) (flow : IndependentVlasovFlow α T f) (n : ℕ)
    {N : ℕ} (b : SignBlock N) (s u : ℝ) (Z : Config N) : ℝ :=
  match b with
  | pair i j _ => predictionL row χ flow n s i j u Z
  | triple i j k _ _ _ Θ => Θ (Z i) (Z k) * predictionL row χ flow n s i j u Z

end SignBlock

/-- Pairwise disjointness of the blocks' label sets. -/
def SignBlocksDisjoint {N r : ℕ} (blocks : Fin r → SignBlock N) : Prop :=
  Pairwise fun e₁ e₂ => Disjoint (SignBlock.indices (blocks e₁))
    (SignBlock.indices (blocks e₂))

/-- Measurability of every multiplier and one uniform `StarBound` for each
block family (used for all-`N` families in the non-vacuity checks).  For a
pair the comparison is the harmless `1 ≲_* 1`; for a triple it is exactly
`|Θ_ik| ≲_* S_ik`. -/
def SignBlocksValid {r : ℕ} (row : ScalesRow)
    (blocks : (N : ℕ) → Fin r → SignBlock N) : Prop :=
  (∀ N e, SignBlock.valid (blocks N e)) ∧
    ∀ e : Fin r, MultiplierStarBound
      (fun N => SignBlock.multiplier (blocks N e))
      (fun N zi zk => if (blocks N e).isTriple then switchS row N zi zk else 1)

/-- The thresholded version of `SignBlocksValid`: the family is indexed only
by `N ≥ N₀`, as required because no block of size `≥ 2` exists at `N = 0,1`. -/
def SignBlocksValidFrom {N₀ r : ℕ} (row : ScalesRow)
    (blocks : (N : ℕ) → N₀ ≤ N → Fin r → SignBlock N) : Prop :=
  (∀ N (hN : N₀ ≤ N) (e : Fin r), SignBlock.valid (blocks N hN e)) ∧
    ∀ e : Fin r, ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧
      ∀ᶠ N : ℕ in atTop, ∀ (hN : N₀ ≤ N) (zi zk : Phase),
        |SignBlock.multiplier (blocks N hN e) zi zk| ≤
          C * (N : ℝ) ^ η *
            (if (blocks N hN e).isTriple then switchS row N zi zk else 1)

/-- Thresholded pairwise disjointness for families indexed by `N ≥ N₀`. -/
def SignBlocksDisjointFrom {N₀ r : ℕ}
    (blocks : (N : ℕ) → N₀ ≤ N → Fin r → SignBlock N) : Prop :=
  ∀ N (hN : N₀ ≤ N), SignBlocksDisjoint (blocks N hN)

/-- The number of triple blocks. -/
def signTripleCount {N r : ℕ} (blocks : Fin r → SignBlock N) : ℕ :=
  ∑ e : Fin r, if (blocks e).isTriple then 1 else 0

/-- The empty family of blocks, used for non-vacuity checks. -/
def emptySignBlocks (N : ℕ) : Fin 0 → SignBlock N := fun e => Fin.elim0 e

/-- Empty blocks satisfy the multiplier-validity predicate. -/
theorem signBlocksValid_empty (row : ScalesRow) : SignBlocksValid row emptySignBlocks := by
  constructor
  · intro N e
    exact Fin.elim0 e
  · intro e
    exact Fin.elim0 e

/-- Empty blocks are pairwise disjoint. -/
theorem signBlocksDisjoint_empty (N : ℕ) : SignBlocksDisjoint (emptySignBlocks N) := by
  intro e
  exact Fin.elim0 e

/-- The product whose expectation is estimated in `eq:sign`. -/
noncomputable def signProduct {α T : ℝ} {f : ℝ → Phase → ℝ}
    (row : ScalesRow) (χ : ℝ → ℝ) (flow : IndependentVlasovFlow α T f) (n : ℕ)
    {N r : ℕ} (blocks : Fin r → SignBlock N) (s : ℝ)
    (u : Fin r → ℝ) (Z : Config N) : ℝ :=
  ∏ e : Fin r, SignBlock.value row χ flow n (blocks e) s (u e) Z

/-! ## Inhabitance of fixed block-count families for large `N` -/

/-- The concrete family of `r` pairwise-disjoint pair blocks using labels
`2e, 2e+1`.  It exists at every `N ≥ 2r` (in particular for all large `N`). -/
noncomputable def signBlocksPairs {r : ℕ} (N : ℕ) (hN : 2 * r ≤ N) :
    Fin r → SignBlock N :=
  fun e =>
    SignBlock.pair
      (⟨2 * (e : ℕ), by have := e.isLt; omega⟩ : Fin N)
      (⟨2 * (e : ℕ) + 1, by have := e.isLt; omega⟩ : Fin N)
      (by
        intro h
        have hval : 2 * (e : ℕ) = 2 * (e : ℕ) + 1 := congrArg Fin.val h
        omega)

lemma signBlocksPairs_valid {r : ℕ} (N : ℕ) (hN : 2 * r ≤ N) :
    ∀ e, SignBlock.valid (signBlocksPairs N hN e) := by
  intro e
  simp [signBlocksPairs, SignBlock.valid]

lemma signBlocksPairs_disjoint {r : ℕ} (N : ℕ) (hN : 2 * r ≤ N) :
    SignBlocksDisjoint (signBlocksPairs N hN) := by
  intro e1 e2 hne
  rw [Finset.disjoint_iff_ne]
  intro a ha b hb habel
  simp only [signBlocksPairs, SignBlock.indices, Finset.mem_insert, Finset.mem_singleton] at ha hb
  have hv : (a : ℕ) = (b : ℕ) := congrArg Fin.val habel
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb] at hv <;> simp at hv <;> omega

theorem exists_signBlocksFamily (row : ScalesRow) (r : ℕ) :
    ∃ n₀ : ℕ, 3 ≤ n₀ ∧ ∃ blocks : (N : ℕ) → n₀ ≤ N → Fin r → SignBlock N,
      SignBlocksValidFrom row blocks ∧ SignBlocksDisjointFrom blocks := by
  refine ⟨max 3 (2 * r), le_max_left _ _, ?_⟩
  let blocks : (N : ℕ) → max 3 (2 * r) ≤ N → Fin r → SignBlock N :=
    fun N hN => signBlocksPairs N (le_trans (le_max_right 3 (2 * r)) hN)
  refine ⟨blocks, ?_, ?_⟩
  · constructor
    · intro N hN e
      exact signBlocksPairs_valid N _ e
    · intro e η hη
      refine ⟨1, zero_le_one, ?_⟩
      filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hNge
      intro hN₀ zi zk
      have hbase : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNge
      have hpow : (1 : ℝ) ≤ (N : ℝ) ^ η := Real.one_le_rpow hbase hη.le
      simp [blocks, signBlocksPairs, SignBlock.multiplier, SignBlock.isTriple]
      exact hpow
  · intro N hN
    exact signBlocksPairs_disjoint N _



/-- Fixed-`N` inhabitance of a disjoint valid block family of `r` pairs. -/
theorem exists_signBlocksAt {r N : ℕ} (hN : 2 * r ≤ N) :
    ∃ blocks : Fin r → SignBlock N,
      SignBlocksDisjoint blocks ∧ ∀ e, SignBlock.valid (blocks e) :=
  ⟨signBlocksPairs N hN, signBlocksPairs_disjoint N hN, signBlocksPairs_valid N hN⟩

/-- For every fixed `r`, disjoint valid `r`-block families exist for all
sufficiently large `N`. -/
theorem eventually_signBlocksAt_nonempty (r : ℕ) :
    ∀ᶠ N : ℕ in atTop,
      Nonempty { blocks : Fin r → SignBlock N //
        SignBlocksDisjoint blocks ∧ ∀ e, SignBlock.valid (blocks e) } := by
  filter_upwards [Filter.eventually_ge_atTop (max 3 (2 * r))] with N hN
  exact ⟨⟨signBlocksPairs N (le_trans (le_max_right 3 (2 * r)) hN),
    signBlocksPairs_disjoint N _, signBlocksPairs_valid N _⟩⟩

/-- For every fixed `r`, there is a threshold `n₀` such that all larger
thresholds also have a valid disjoint family of `r` pair blocks, indexed
by `N ≥ n₀`. -/
theorem eventually_exists_signBlocksFamily (row : ScalesRow) (r : ℕ) :
    ∀ᶠ n₀ : ℕ in atTop,
      ∃ blocks : (N : ℕ) → n₀ ≤ N → Fin r → SignBlock N,
        SignBlocksValidFrom row blocks ∧ SignBlocksDisjointFrom blocks := by
  let n₀₀ := max 3 (2 * r)
  filter_upwards [Filter.eventually_ge_atTop n₀₀] with n₀ hn₀
  let blocks : (N : ℕ) → n₀ ≤ N → Fin r → SignBlock N :=
    fun N hN => signBlocksPairs N (le_trans (le_trans (le_max_right 3 (2 * r)) hn₀) hN)
  refine ⟨blocks, ?_, ?_⟩
  · constructor
    · intro N hN e
      exact signBlocksPairs_valid N _ e
    · intro e η hη
      refine ⟨1, zero_le_one, ?_⟩
      filter_upwards [Filter.eventually_ge_atTop (1 : ℕ)] with N hNge
      intro hN₀ zi zk
      have hbase : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNge
      have hpow : (1 : ℝ) ≤ (N : ℝ) ^ η := Real.one_le_rpow hbase hη.le
      simp [blocks, signBlocksPairs, SignBlock.multiplier, SignBlock.isTriple]
      exact hpow
  · intro N hN
    exact signBlocksPairs_disjoint N _

/-- Initial value of the explicit predicted paths (formerly the `initial`
field of `PredictionData`). -/
lemma predictedPath_initial {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s : ℝ} (hs : s ∈ profileTimeInterval T)
    (χ : ℝ → ℝ) (row : ScalesRow) (n : ℕ) (N : ℕ) (i j k : Fin N) (Z : Config N) :
    predictedPath α χ row Φ n s N i j k 0 Z = Z k :=
  predictedPath_zero hΦ hs χ row n N i j k Z


end RieszChaos
