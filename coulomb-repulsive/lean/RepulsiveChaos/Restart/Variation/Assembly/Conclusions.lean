module
public import RepulsiveChaos.Restart.Variation.Assembly.Defs
public import RepulsiveChaos.Restart.Variation.Assembly.Premises
public import RepulsiveChaos.Restart.Variation.Assembly.ColourSums
public import RepulsiveChaos.Restart.Variation.Assembly.ShellFacts
public import RepulsiveChaos.Restart.Pure.Colour
public import RepulsiveChaos.Restart.Pure.Positive

/-! Section G of the plan `VariationAssemblySplit.lean`: deterministic conclusions at one array. -/

@[expose] public section
namespace RepulsiveChaos.VariationAssembly
open MeasureTheory Set
open Classical
open scoped ENNReal

/-- (VG1) A colouring `κ` with `Z ∈ GJ (I_κ)` and `Z ∉ sigEvent κ S` has a small signed colour sum. -/
theorem signed_good_colour (δ σ : ℝ) {N : ℕ} (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (a b : ℝ) (back late : Bool)
    (sh : RestartShell) (ball B C₁ Cb : ℝ) (Kb : ℕ) (γ₀ γf η₅ η₆ Bg Bm Cgg BI : ℝ) (GJ : Finset (Fin N) → Set (Config N))
    (Z : Config N) (S₀ : Finset (Fin N))
    (hF : VTShellFacts δ N late sh f φ b ball Bg Bm Cgg BI)
    (hP : VTBase δ σ f φ a b back late sh ball B Cb Kb GJ Z S₀)
    (hnum : NumProfile δ N (shellU δ N sh.r) (shellEll δ N late sh.r) (shellMass δ N late sh.r) (lagEnd δ N late)
      Bg Bm Cgg BI B C₁ Cb Kb γ₀ γf η₅ η₆)
    (hN : 0 < N) (hell : 0 < shellEll δ N late sh.r) (hU : 0 ≤ shellU δ N sh.r) (hBg : 0 ≤ Bg) (hCb : 0 ≤ Cb)
    (hLb : 0 ≤ Cb*logScale N^Kb) (κ : Fin N → Bool) (hκ : Z ∈ GJ (colourT κ)) (S : Finset (Fin N)) (hS : S ⊆ S₀)
    (hZ : Z ∉ sigEvent δ γ₀ η₅ (markLaw f b) (shellGradient δ N late sh f φ b)
      (classCoef δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b κ) κ S) :
    |∑ j ∈ colourF κ ∩ S, ∑ i ∈ colourT κ ∩ S, shellGradient δ N late sh f φ b (Z i) (Z j)
        (classCoef δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b κ Z i)| <
      spacingD N*(N:ℝ)^((1/6-δ/8)-η₅) := by
  dsimp only [NumProfile] at hnum
  obtain ⟨h1, -, h3, -, -, -, -, -, -⟩ := hnum
  have hcc : ∀ i, ‖classCoef δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b κ Z i‖ ≤
      ‖coefficient δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b Z (colourT κ) i‖ := by
    intro i
    unfold classCoef
    split_ifs with hi
    · exact norm_fst_le _
    · rw [norm_zero]
      exact norm_nonneg _
  have hell0 : 0 ≤ shellEll δ N late sh.r := hell.le
  have hpos : 0 ≤ shellEll δ N late sh.r + likelihoodScale δ N*(spacingD N)^2 :=
    add_nonneg hell0 (mul_nonneg (by unfold likelihoodScale; positivity) (sq_nonneg _))
  have hCm : 0 ≤ Cb*logScale N^Kb*(shellEll δ N late sh.r+likelihoodScale δ N*(spacingD N)^2) :=
    mul_nonneg hLb hpos
  have hUe : 0 ≤ shellU δ N sh.r/shellEll δ N late sh.r := div_nonneg hU hell0
  have hc : ∀ i ∈ S₀, ‖classCoef δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b κ Z i‖ ≤
      Cb*logScale N^Kb*(shellEll δ N late sh.r+likelihoodScale δ N*(spacingD N)^2) :=
    fun i hi => (hcc i).trans ((hP.coef (colourT κ) hκ).1 i hi)
  -- first conjunct of sigEvent: the sup bound
  have hpart1 : ∀ j ∈ colourF κ ∩ S, |∑ i ∈ colourT κ ∩ S,
      shellGradient δ N late sh f φ b (Z i) (Z j)
        (classCoef δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b κ Z i)| ≤
      spacingD N*(N:ℝ)^(-γ₀) := by
    intro j hj
    have hjS : j ∈ S := (Finset.mem_inter.1 hj).2
    have hκj : κ j = false := by simpa [colourF] using (Finset.mem_inter.1 hj).1
    have hjI : j ∉ colourT κ := fun h => by simp [colourT, hκj] at h
    have hs := signed_sup_bound (shellGradient δ N late sh f φ b)
      (fun z z' => shellVisit δ N late sh.r ball φ b z z') Z
      (Bg*(shellU δ N sh.r/shellEll δ N late sh.r)) (Cb*logScale N^Kb*(1+shellMass δ N late sh.r))
      (Cb*logScale N^Kb*(shellEll δ N late sh.r+likelihoodScale δ N*(spacingD N)^2))
      (mul_nonneg hBg hUe) hCm hF.I_symm hF.I_nn hF.g_vis S₀ S (colourT κ) hS
      (fun i => classCoef δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b κ Z i) hc
      hP.rows j hjS hjI
    exact hs.trans h1
  -- second conjunct of sigEvent: the variance bound
  have hσ : 0 ≤ lagEnd δ N late := by
    unfold lagEnd radiusR avgTau
    split_ifs <;> positivity
  have hcore : 0 ≤ coreM δ N := by
    unfold coreM charge
    positivity
  have hQ : (∑ i ∈ S₀, ‖classCoef δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b κ Z i‖^2) ≤
      Cb*logScale N^Kb*spacingD N :=
    (Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hcc i) 2)).trans (hP.coef (colourT κ) hκ).2
  have hGr : 0 ≤ Cb*logScale N^Kb*(coreM δ N*(lagEnd δ N late)^3+(lagEnd δ N late)^4) :=
    mul_nonneg hLb (add_nonneg (mul_nonneg hcore (pow_nonneg hσ 3)) (pow_nonneg (hσ) 4))
  have hvar := gram_variance_bound (markLaw f b) (shellGradient δ N late sh f φ b) Z S₀ S (colourT κ) hS
    (fun i => classCoef δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b κ Z i)
    (Cb*logScale N^Kb*spacingD N) (Cb*logScale N^Kb*(coreM δ N*(lagEnd δ N late)^3+(lagEnd δ N late)^4))
    hQ hGr hP.gram
  -- the third conjunct fails, since `Z ∉ sigEvent`
  have hnot : ¬ (spacingD N*(N:ℝ)^((1/6-δ/8)-η₅) ≤ |∑ j ∈ colourF κ ∩ S, ∑ i ∈ colourT κ ∩ S,
      shellGradient δ N late sh f φ b (Z i) (Z j)
        (classCoef δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b κ Z i)|) := by
    intro hle
    apply hZ
    simp only [sigEvent, Set.mem_setOf_eq]
    exact ⟨hpart1, hvar.trans h3, hle⟩
  exact not_le.1 hnot

/-- (VG3) A colouring with `Z ∈ GJ (I_κ)`, `Z ∉ posEvent κ S` has a small positive colour sum. -/
theorem pos_good_colour (δ σ : ℝ) {N : ℕ} (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (a b : ℝ) (back late : Bool)
    (sh : RestartShell) (ball B C₁ Cb : ℝ) (Kb : ℕ) (γ₀ γf η₅ η₆ Bg Bm Cgg BI : ℝ) (GJ : Finset (Fin N) → Set (Config N))
    (Z : Config N) (S₀ : Finset (Fin N))
    (hF : VTShellFacts δ N late sh f φ b ball Bg Bm Cgg BI)
    (hP : VTBase δ σ f φ a b back late sh ball B Cb Kb GJ Z S₀)
    (hnum : NumProfile δ N (shellU δ N sh.r) (shellEll δ N late sh.r) (shellMass δ N late sh.r) (lagEnd δ N late)
      Bg Bm Cgg BI B C₁ Cb Kb γ₀ γf η₅ η₆)
    (hN : 0 < N) (hell : 0 < shellEll δ N late sh.r) (hU : 0 ≤ shellU δ N sh.r) (hBm : 0 ≤ Bm) (hCb : 0 ≤ Cb)
    (hC₁ : 0 ≤ C₁) (hLb : 0 ≤ Cb*logScale N^Kb) (κ : Fin N → Bool) (hκ : Z ∈ GJ (colourT κ)) (S : Finset (Fin N)) (hS : S ⊆ S₀)
    (hZ : Z ∉ posEvent δ γ₀ η₆ (markLaw f b) (costClamp δ N late sh ball φ b)
      (classWeight δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b (4*C₁) κ) κ S) :
    ∑ j ∈ colourF κ ∩ S, ∑ i ∈ colourT κ ∩ S, costClamp δ N late sh ball φ b (Z i) (Z j)
        (classWeight δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b (4*C₁) κ Z i) <
      spacingD N*(N:ℝ)^((1/6-δ/8)-η₆) := by
  dsimp only [NumProfile] at hnum
  obtain ⟨-, h2, -, h4, -, -, -, -, -⟩ := hnum
  have hell0 : 0 ≤ shellEll δ N late sh.r := hell.le
  have hpos : 0 ≤ shellEll δ N late sh.r + likelihoodScale δ N*(spacingD N)^2 :=
    add_nonneg hell0 (mul_nonneg (by unfold likelihoodScale; positivity) (sq_nonneg _))
  have hCm : 0 ≤ Cb*logScale N^Kb*(shellEll δ N late sh.r+likelihoodScale δ N*(spacingD N)^2) :=
    mul_nonneg hLb hpos
  have hK₀ : 0 ≤ 4*C₁ := by linarith
  have hw0 : ∀ i, 0 ≤ classWeight δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b (4*C₁) κ Z i := by
    intro i
    unfold classWeight
    split_ifs
    · exact div_nonneg (mul_nonneg hK₀ (norm_nonneg _)) hell0
    · exact le_rfl
  have hWm : 0 ≤ 4*C₁*(Cb*logScale N^Kb*(shellEll δ N late sh.r+likelihoodScale δ N*(spacingD N)^2))/shellEll δ N late sh.r :=
    div_nonneg (mul_nonneg hK₀ hCm) hell0
  have hwle : ∀ i ∈ S₀, classWeight δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b (4*C₁) κ Z i ≤
      4*C₁*(Cb*logScale N^Kb*(shellEll δ N late sh.r+likelihoodScale δ N*(spacingD N)^2))/shellEll δ N late sh.r := by
    intro i hi
    unfold classWeight
    split_ifs
    · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ((hP.coef (colourT κ) hκ).1 i hi) hK₀) hell0
    · exact hWm
  have hUe : 0 ≤ shellU δ N sh.r := hU
  -- the first conjunct of posEvent: the sup bound
  have hpart1 : ∀ j ∈ colourF κ ∩ S, ∑ i ∈ colourT κ ∩ S,
      costClamp δ N late sh ball φ b (Z i) (Z j)
        (classWeight δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b (4*C₁) κ Z i) ≤
      spacingD N*(N:ℝ)^(-γ₀) := by
    intro j hj
    have hjS : j ∈ S := (Finset.mem_inter.1 hj).2
    have hκj : κ j = false := by simpa [colourF] using (Finset.mem_inter.1 hj).1
    have hjI : j ∉ colourT κ := fun h => by simp [colourT, hκj] at h
    have hs := pos_sup_bound (costClamp δ N late sh ball φ b)
      (fun z z' => shellVisit δ N late sh.r ball φ b z z') Z
      (Bm*shellU δ N sh.r) (Cb*logScale N^Kb*(1+shellMass δ N late sh.r))
      (4*C₁*(Cb*logScale N^Kb*(shellEll δ N late sh.r+likelihoodScale δ N*(spacingD N)^2))/shellEll δ N late sh.r)
      (mul_nonneg hBm hUe) hWm hF.I_symm hF.I_nn (fun z z' s hs => hF.M_lin z z' s hs) hF.M_nn
      S₀ S (colourT κ) hS
      (fun i => classWeight δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b (4*C₁) κ Z i)
      (fun i => hw0 i) hwle hP.rows j hjS hjI
    exact hs.trans h2
  -- the second conjunct of posEvent: the mean bound
  have hwclass : ∀ i ∈ colourT κ, classWeight δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b (4*C₁) κ Z i =
      4*C₁*‖coefficient δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b Z (colourT κ) i‖/shellEll δ N late sh.r := by
    intro i hi
    unfold classWeight
    rw [if_pos (Finset.mem_filter.1 hi).2]
  have hσ : 0 ≤ lagEnd δ N late := by
    unfold lagEnd radiusR avgTau
    split_ifs <;> positivity
  have hmass : 0 ≤ shellMass δ N late sh.r := by
    unfold shellMass
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg N) hσ) (sq_nonneg _)
  have hmean := pos_mean_bound hN (markLaw f b) (costClamp δ N late sh ball φ b) Z
    (Bm*shellU δ N sh.r) (shellMass δ N late sh.r) (4*C₁) (shellEll δ N late sh.r) (Cb*logScale N^Kb*spacingD N)
    (mul_nonneg hBm hUe) hmass hell (fun z s hs => hF.M_mean z s hs) hF.M_nn S₀ S (colourT κ) hS
    (fun i => ‖coefficient δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b Z (colourT κ) i‖)
    (fun i => norm_nonneg _) hK₀ (hP.coef (colourT κ) hκ).2
  have hpart2 : (∑ i ∈ colourT κ ∩ S, ∫ w, costClamp δ N late sh ball φ b (Z i) w
      (classWeight δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b (4*C₁) κ Z i) ∂markLaw f b) *(N:ℝ) ≤
      (N:ℝ)^((1/6-δ/8)-γ₀)*spacingD N := by
    have hsum : (∑ i ∈ colourT κ ∩ S, ∫ w, costClamp δ N late sh ball φ b (Z i) w
        (classWeight δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b (4*C₁) κ Z i) ∂markLaw f b) =
        ∑ i ∈ colourT κ ∩ S, ∫ w, costClamp δ N late sh ball φ b (Z i) w
          (4*C₁*‖coefficient δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b Z (colourT κ) i‖/shellEll δ N late sh.r) ∂markLaw f b :=
      Finset.sum_congr rfl (fun i hi => by rw [hwclass i (Finset.mem_inter.1 hi).1])
    rw [hsum]
    exact hmean.trans h4
  have hnot : ¬ (spacingD N*(N:ℝ)^((1/6-δ/8)-η₆) ≤ ∑ j ∈ colourF κ ∩ S, ∑ i ∈ colourT κ ∩ S,
      costClamp δ N late sh ball φ b (Z i) (Z j)
        (classWeight δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b (4*C₁) κ Z i)) := by
    intro hle
    apply hZ
    simp only [posEvent, Set.mem_setOf_eq]
    exact ⟨hpart1, hpart2, hle⟩
  exact not_le.1 hnot

/-- (VG5) The last conjunct: pure algebra on the rows of `I`. -/
theorem vt11_last {N' : ℕ} (S₀ : Finset (Fin N')) (Z : Config N') (I : Phase → Phase → ℝ) (U ell m Λ X : ℝ) (hell : 0 < ell) (hU : 0 ≤ U) (hΛ : 0 ≤ Λ)
    (hrows : ∀ i ∈ S₀, (∑ j ∈ S₀.filter (fun j => j ≠ i), I (Z i) (Z j)) ≤ Λ*(1+m))
    (hI : ∀ z z', 0 ≤ I z z') (hm : 0 ≤ m) (hratio : U*(1+m)/ell ≤ X) :
    ∀ i ∈ S₀, (∑ j ∈ S₀.filter (fun j => j ≠ i), U*I (Z i) (Z j)/ell) ≤ Λ*X := by
  intro i hi
  have hUe : 0 ≤ U/ell := div_nonneg hU hell.le
  calc (∑ j ∈ S₀.filter (fun j => j ≠ i), U*I (Z i) (Z j)/ell)
      = (U/ell) * ∑ j ∈ S₀.filter (fun j => j ≠ i), I (Z i) (Z j) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun j _ => by ring)
    _ ≤ (U/ell) * (Λ*(1+m)) := mul_le_mul_of_nonneg_left (hrows i hi) hUe
    _ = Λ * (U*(1+m)/ell) := by ring
    _ ≤ Λ * X := mul_le_mul_of_nonneg_left hratio hΛ

/-- Helper: the rpow split of the colour threshold. -/
theorem thresh_split (δ : ℝ) {N : ℕ} (hN : 0 < (N:ℝ)) (η : ℝ) :
    spacingD N*(N:ℝ)^((1/6-δ/8)-η) = likelihoodScale δ N*spacingD N*(N:ℝ)^(-η) := by
  unfold likelihoodScale
  rw [sub_eq_add_neg, Real.rpow_add hN]
  ring

/-- Helper: the bad colourings are at most the two exceptional counts. -/
theorem bad_card_le {N : ℕ} (good P Q : (Fin N → Bool) → Prop) [DecidablePred good]
    [DecidablePred P] [DecidablePred Q] (hg : ∀ κ, ¬ good κ → P κ ∨ Q κ) (ε : ℝ)
    (hP : ((Finset.univ.filter P).card : ℝ) < ε) (hQ : ((Finset.univ.filter Q).card : ℝ) < ε) :
    ((Finset.univ.filter (fun κ => ¬ good κ)).card : ℝ) ≤ 2*ε := by
  have hsub : Finset.univ.filter (fun κ => ¬ good κ) ⊆ Finset.univ.filter P ∪ Finset.univ.filter Q := by
    intro κ hκ
    rw [Finset.mem_filter] at hκ
    rcases hg κ hκ.2 with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
  have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have h2 : ((Finset.univ.filter (fun κ => ¬ good κ)).card : ℝ) ≤
      ((Finset.univ.filter P).card : ℝ) + ((Finset.univ.filter Q).card : ℝ) := by
    exact_mod_cast h1
  linarith

/-- Helper: a norm bound for a sum of at most `N` terms. -/
theorem sum_norm_le_N {N : ℕ} (s : Finset (Fin N)) (C : Fin N → Phase × ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ k, ‖C k‖ ≤ c) : ‖∑ k ∈ s, C k‖ ≤ (N:ℝ)*c := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun k _ => h k)).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (colourSum_card_le s) hc

/-- Helper: the subset reindexing of the pair sums. -/
theorem rep_sum_le {N : ℕ} (S S₀ : Finset (Fin N)) (hS : S ⊆ S₀) (F : Fin N → Fin N → ℝ)
    (hF0 : ∀ i j, 0 ≤ F i j) :
    ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i ≠ j), F i j ≤ ∑ i ∈ S₀, ∑ j ∈ S₀.filter (fun j => j ≠ i), F i j := by
  have hin : ∀ i ∈ S, ∑ j ∈ S.filter (fun j => i ≠ j), F i j ≤ ∑ j ∈ S₀.filter (fun j => j ≠ i), F i j := by
    intro i _
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj
      rw [Finset.mem_filter] at hj ⊢
      exact ⟨hS hj.1, Ne.symm hj.2⟩
    · intro j _ _
      exact hF0 i j
  calc ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i ≠ j), F i j
      ≤ ∑ i ∈ S, ∑ j ∈ S₀.filter (fun j => j ≠ i), F i j := Finset.sum_le_sum hin
    _ ≤ ∑ i ∈ S₀, ∑ j ∈ S₀.filter (fun j => j ≠ i), F i j :=
        Finset.sum_le_sum_of_subset_of_nonneg hS (fun i _ _ => Finset.sum_nonneg (fun j _ => hF0 i j))

/-- Helper: pull a constant out of the pair sums. -/
theorem sum2_mul {N : ℕ} (S₀ : Finset (Fin N)) (c : ℝ) (F : Fin N → Fin N → ℝ) :
    ∑ i ∈ S₀, ∑ j ∈ S₀.filter (fun j => j ≠ i), c*F i j
      = c*∑ i ∈ S₀, ∑ j ∈ S₀.filter (fun j => j ≠ i), F i j := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun i _ => by rw [Finset.mul_sum])

/-- (VG2) The signed conjunct of VT11 at one array (`back` arbitrary). -/
theorem vt11_signed (δ σ : ℝ) {N : ℕ} (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (a b : ℝ) (back late : Bool)
    (sh : RestartShell) (ball B C₁ Cb : ℝ) (Kb : ℕ) (γ₀ γf η₅ η₆ Bud Bg Bm Cgg BI : ℝ) (GJ : Finset (Fin N) → Set (Config N))
    (Z : Config N) (S₀ : Finset (Fin N))
    (hF : VTShellFacts δ N late sh f φ b ball Bg Bm Cgg BI)
    (hP : VTProfile δ σ f φ a b back late sh ball B C₁ Cb Kb γ₀ η₅ η₆ Bud GJ Z S₀)
    (hnum : NumProfile δ N (shellU δ N sh.r) (shellEll δ N late sh.r) (shellMass δ N late sh.r) (lagEnd δ N late)
      Bg Bm Cgg BI B C₁ Cb Kb γ₀ γf η₅ η₆)
    (hN : 2 ≤ N) (hell : 0 < shellEll δ N late sh.r) (hU : 0 ≤ shellU δ N sh.r) (hBg : 0 ≤ Bg) (hBm : 0 ≤ Bm)
    (hC₁ : 0 ≤ C₁) (hCb : 0 ≤ Cb) (hB : 0 ≤ B) (hLb : 0 ≤ Cb*logScale N^Kb) (S : Finset (Fin N)) (hS : S ⊆ S₀)
    (hlist : ((N-S.card:ℕ):ℝ) ≤ Bud) :
    |∑ i ∈ S, ∑ j ∈ S.filter (fun j => i ≠ j), shellGradient δ N late sh f φ b (Z i) (Z j)
        (coefficient δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b Z Finset.univ i).1| ≤
      likelihoodScale δ N*spacingD N*(N:ℝ)^(-γf) := by
  have hNpos : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN0 : 0 < N := by omega
  have hell0 : 0 ≤ shellEll δ N late sh.r := hell.le
  have hBd : 0 ≤ B*(spacingD N)^2 := mul_nonneg hB (sq_nonneg _)
  have hUe : 0 ≤ shellU δ N sh.r/shellEll δ N late sh.r := div_nonneg hU hell0
  have hnum' := hnum
  dsimp only [NumProfile] at hnum'
  obtain ⟨-, -, -, -, h5, h6, -, h8, -⟩ := hnum'
  let Cv : Fin N → Fin N → Phase × ℝ := fun i k =>
    clipImpulse (shellEll δ N late sh.r) (B*(spacingD N)^2) (impulseAtEnd δ σ N back f φ a b (Z i) (Z k))
  let G : Fin N → Fin N → Phase →L[ℝ] ℝ := fun i j => shellGradient δ N late sh f φ b (Z i) (Z j)
  let X : Fin N → Fin N → Fin N → ℝ := fun i j k => if i ∈ S ∧ j ∈ S then G i j (Cv i k).1 else 0
  -- (a) the coefficient splits
  have hL : ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i ≠ j), shellGradient δ N late sh f φ b (Z i) (Z j)
      (coefficient δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b Z Finset.univ i).1
      = ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i ≠ j), G i j (∑ k ∈ Finset.univ.filter (fun k => k ≠ i), Cv i k).1 :=
    Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => rfl))
  rw [hL, signed_full_split S G Cv]
  have hsumκ : ∀ κ : Fin N → Bool, ∑ i, ∑ j, ∑ k, (if κ i = true ∧ κ j = false ∧ κ k = true ∧ i ≠ j ∧ k ≠ i then X i j k else 0)
      = ∑ j ∈ colourF κ ∩ S, ∑ i ∈ colourT κ ∩ S, G i j (∑ k ∈ (colourT κ).filter (fun k => k ≠ i), (Cv i k).1) :=
    fun κ => signed_colour_sum_eq S G Cv κ
  have hcc : ∀ κ : Fin N → Bool, ∀ i j : Fin N, κ i = true →
      G i j (∑ k ∈ (colourT κ).filter (fun k => k ≠ i), (Cv i k).1)
        = shellGradient δ N late sh f φ b (Z i) (Z j)
          (classCoef δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b κ Z i) := by
    intro κ i j hi
    rw [classCoef_eq δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b κ Z i hi]
  -- the good colourings
  let good : (Fin N → Bool) → Prop := fun κ =>
    Z ∈ GJ (colourT κ) ∧ Z ∉ sigEvent δ γ₀ η₅ (markLaw f b) (shellGradient δ N late sh f φ b)
      (classCoef δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b κ) κ S ∧
    Z ∉ posEvent δ γ₀ η₆ (markLaw f b) (costClamp δ N late sh ball φ b)
      (classWeight δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b (4*C₁) κ) κ S
  have hgoodT : ∀ κ, good κ → |∑ i, ∑ j, ∑ k, (if κ i = true ∧ κ j = false ∧ κ k = true ∧ i ≠ j ∧ k ≠ i then X i j k else 0)|
      ≤ spacingD N*(N:ℝ)^((1/6-δ/8)-η₅) := by
    rintro κ ⟨hκ, hsig, -⟩
    have hv := signed_good_colour δ σ f φ a b back late sh ball B C₁ Cb Kb γ₀ γf η₅ η₆ Bg Bm Cgg BI GJ Z S₀
      hF hP.base hnum (by omega) hell hU hBg hCb hLb κ hκ S hS hsig
    have e : ∑ j ∈ colourF κ ∩ S, ∑ i ∈ colourT κ ∩ S, G i j (∑ k ∈ (colourT κ).filter (fun k => k ≠ i), (Cv i k).1)
        = ∑ j ∈ colourF κ ∩ S, ∑ i ∈ colourT κ ∩ S, shellGradient δ N late sh f φ b (Z i) (Z j)
          (classCoef δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b κ Z i) :=
      Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i hi =>
        hcc κ i j (by simpa [colourT] using (Finset.mem_inter.1 hi).1)))
    rw [hsumκ κ, e]
    exact hv.le
  have hG : ∀ i j : Fin N, ‖G i j‖ ≤ Cgg*(shellU δ N sh.r/shellEll δ N late sh.r) :=
    fun i j => hF.g_sup (Z i) (Z j)
  have hCg : 0 ≤ Cgg*(shellU δ N sh.r/shellEll δ N late sh.r) :=
    le_trans (norm_nonneg _) (hF.g_sup (Z ⟨0, hN0⟩) (Z ⟨0, hN0⟩))
  have hCc : 0 ≤ shellEll δ N late sh.r + 2*(B*(spacingD N)^2) := by linarith
  have hC : ∀ i k : Fin N, ‖(Cv i k).1‖ ≤ shellEll δ N late sh.r + 2*(B*(spacingD N)^2) :=
    fun i k => (norm_fst_le _).trans (clip_norm_le_cap _ _ hell0 hBd _)
  have hall : ∀ κ : Fin N → Bool,
      |∑ i, ∑ j, ∑ k, (if κ i = true ∧ κ j = false ∧ κ k = true ∧ i ≠ j ∧ k ≠ i then X i j k else 0)| ≤ (N:ℝ)^5 := by
    intro κ
    rw [hsumκ κ]
    exact (signed_sum_crude S G Cv κ _ _ hCg hCc hG hC).trans h6
  have hbad : ((Finset.univ.filter (fun κ : Fin N → Bool => ¬ good κ)).card : ℝ)
      ≤ (2*(N:ℝ)^(-100:ℤ))*2^N := by
    have h := bad_card_le good (fun κ => Z ∉ GJ (colourT κ))
      (fun κ => Z ∈ sigEvent δ γ₀ η₅ (markLaw f b) (shellGradient δ N late sh f φ b)
        (classCoef δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b κ) κ S ∨
        Z ∈ posEvent δ γ₀ η₆ (markLaw f b) (costClamp δ N late sh ball φ b)
        (classWeight δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b (4*C₁) κ) κ S)
      (fun κ hκ => by
        by_cases hz1 : Z ∈ GJ (colourT κ)
        · by_cases hz2 : Z ∈ sigEvent δ γ₀ η₅ (markLaw f b) (shellGradient δ N late sh f φ b)
            (classCoef δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b κ) κ S
          · exact Or.inr (Or.inl hz2)
          · by_cases hz3 : Z ∈ posEvent δ γ₀ η₆ (markLaw f b) (costClamp δ N late sh ball φ b)
              (classWeight δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b (4*C₁) κ) κ S
            · exact Or.inr (Or.inr hz3)
            · exact (hκ ⟨hz1, hz2, hz3⟩).elim
        · exact Or.inl hz1)
      ((N:ℝ)^(-100:ℤ)*2^N) hP.gj (hP.cols S hlist)
    exact h.trans (le_of_eq (by ring))
  have hT3 := signed_colour_average_sources hN X good (spacingD N*(N:ℝ)^((1/6-δ/8)-η₅)) ((N:ℝ)^5)
    (2*(N:ℝ)^(-100:ℤ)) (by unfold spacingD; positivity) (by positivity) (by positivity) hgoodT hall (by convert hbad)
  rw [thresh_split δ hNpos η₅] at hT3
  have hT3' : |∑ i, ∑ j, ∑ k, (if i ≠ j ∧ k ≠ i ∧ k ≠ j then (if i ∈ S ∧ j ∈ S then G i j (Cv i k).1 else 0) else 0)|
      ≤ 8*(likelihoodScale δ N*spacingD N*(N:ℝ)^(-η₅) + 2*(N:ℝ)^(-100:ℤ)*(N:ℝ)^5) := hT3
  -- (c) the repeated source
  have hterm : ∀ i j : Fin N, |G i j (Cv i j).1| ≤
      Bg*((shellU δ N sh.r/shellEll δ N late sh.r)*shellVisit δ N late sh.r ball φ b (Z i) (Z j)*‖Cv i j‖) := by
    intro i j
    have hI0 := hF.I_nn (Z i) (Z j)
    calc |G i j (Cv i j).1| = ‖G i j (Cv i j).1‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖G i j‖*‖(Cv i j).1‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (Bg*(shellU δ N sh.r/shellEll δ N late sh.r)*shellVisit δ N late sh.r ball φ b (Z i) (Z j))*‖Cv i j‖ :=
          mul_le_mul (hF.g_vis (Z i) (Z j)) (norm_fst_le _) (norm_nonneg _)
            (mul_nonneg (mul_nonneg hBg hUe) hI0)
      _ = Bg*((shellU δ N sh.r/shellEll δ N late sh.r)*shellVisit δ N late sh.r ball φ b (Z i) (Z j)*‖Cv i j‖) := by ring
  have hFnn : ∀ i j : Fin N, 0 ≤ Bg*((shellU δ N sh.r/shellEll δ N late sh.r)*shellVisit δ N late sh.r ball φ b (Z i) (Z j)*‖Cv i j‖) :=
    fun i j => mul_nonneg hBg (mul_nonneg (mul_nonneg hUe (hF.I_nn _ _)) (norm_nonneg _))
  have hT2a : |∑ i ∈ S, ∑ j ∈ S.filter (fun j => i ≠ j), G i j (Cv i j).1|
      ≤ ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i ≠ j),
          Bg*((shellU δ N sh.r/shellEll δ N late sh.r)*shellVisit δ N late sh.r ball φ b (Z i) (Z j)*‖Cv i j‖) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ =>
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun j _ => hterm i j))))
  have hT2 : |∑ i ∈ S, ∑ j ∈ S.filter (fun j => i ≠ j), G i j (Cv i j).1| ≤
      Bg*∑ i ∈ S₀, ∑ j ∈ S₀.filter (fun j => j ≠ i),
        (shellU δ N sh.r/shellEll δ N late sh.r)*shellVisit δ N late sh.r ball φ b (Z i) (Z j)*‖Cv i j‖ :=
    hT2a.trans ((rep_sum_le S S₀ hS (fun i j => Bg*((shellU δ N sh.r/shellEll δ N late sh.r)*shellVisit δ N late sh.r ball φ b (Z i) (Z j)*‖Cv i j‖)) hFnn).trans
      (le_of_eq (sum2_mul S₀ Bg (fun i j => (shellU δ N sh.r/shellEll δ N late sh.r)*shellVisit δ N late sh.r ball φ b (Z i) (Z j)*‖Cv i j‖))))
  have hR0 : 0 ≤ ∑ i ∈ S₀, ∑ j ∈ S₀.filter (fun j => j ≠ i),
      (shellU δ N sh.r/shellEll δ N late sh.r)*shellVisit δ N late sh.r ball φ b (Z i) (Z j)*‖Cv i j‖ :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
      mul_nonneg (mul_nonneg hUe (hF.I_nn _ _)) (norm_nonneg _)))
  have hRW : ∑ i ∈ S₀, ∑ j ∈ S₀.filter (fun j => j ≠ i),
      (shellU δ N sh.r/shellEll δ N late sh.r)*shellVisit δ N late sh.r ball φ b (Z i) (Z j)*‖Cv i j‖
      ≤ Cb*logScale N^Kb*((spacingD N*(lagEnd δ N late)^2+radiusR δ N+avgTau δ N*spacingD N/radiusR δ N)+
        likelihoodScale δ N*(shellU δ N sh.r/shellEll δ N late sh.r*(1+shellMass δ N late sh.r)*
        (shellEll δ N late sh.r+B*(spacingD N)^2))) := hP.base.rep
  have hW0 := hR0.trans hRW
  have s1 := mul_le_mul_of_nonneg_left hRW hBg
  have s2 := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hC₁) hBm) hW0
  refine (abs_add_le _ _).trans ?_
  linarith [hT3', hT2, s1, s2, h5, h8]

/-- (VG4) The positive conjunct at one array. -/
theorem vt11_positive (δ σ : ℝ) {N : ℕ} (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (a b : ℝ) (back late : Bool)
    (sh : RestartShell) (ball B C₁ Cb : ℝ) (Kb : ℕ) (γ₀ γf η₅ η₆ Bud Bg Bm Cgg BI : ℝ) (GJ : Finset (Fin N) → Set (Config N))
    (Z : Config N) (S₀ : Finset (Fin N))
    (hF : VTShellFacts δ N late sh f φ b ball Bg Bm Cgg BI)
    (hP : VTProfile δ σ f φ a b back late sh ball B C₁ Cb Kb γ₀ η₅ η₆ Bud GJ Z S₀)
    (hnum : NumProfile δ N (shellU δ N sh.r) (shellEll δ N late sh.r) (shellMass δ N late sh.r) (lagEnd δ N late)
      Bg Bm Cgg BI B C₁ Cb Kb γ₀ γf η₅ η₆)
    (hN : 2 ≤ N) (hell : 0 < shellEll δ N late sh.r) (hU : 0 ≤ shellU δ N sh.r) (hBg : 0 ≤ Bg) (hBm : 0 ≤ Bm)
    (hCb : 0 ≤ Cb) (hB : 0 ≤ B) (hC₁ : 0 < C₁) (hLb : 0 ≤ Cb*logScale N^Kb) (S : Finset (Fin N)) (hS : S ⊆ S₀)
    (hlist : ((N-S.card:ℕ):ℝ) ≤ Bud) :
    (∑ i ∈ S, ∑ j ∈ S.filter (fun j => i ≠ j), costClamp δ N late sh ball φ b (Z i) (Z j)
        (C₁*‖coefficient δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b Z Finset.univ i‖/
          shellEll δ N late sh.r)) ≤
      likelihoodScale δ N*spacingD N*(N:ℝ)^(-γf) := by
  have hNpos : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN0 : 0 < N := by omega
  have hC₁0 : 0 ≤ C₁ := hC₁.le
  have hell0 : 0 ≤ shellEll δ N late sh.r := hell.le
  have hBd : 0 ≤ B*(spacingD N)^2 := mul_nonneg hB (sq_nonneg _)
  have hUe : 0 ≤ shellU δ N sh.r/shellEll δ N late sh.r := div_nonneg hU hell0
  have hK2 : 0 ≤ 2*(C₁/shellEll δ N late sh.r) := mul_nonneg (by norm_num) (div_nonneg hC₁0 hell0)
  have hBI0 : 0 ≤ BI := le_trans (hF.I_nn (Z ⟨0, hN0⟩) (Z ⟨0, hN0⟩)) (hF.I_bd _ _)
  have hCc : 0 ≤ shellEll δ N late sh.r + 2*(B*(spacingD N)^2) := by linarith
  have hnum' := hnum
  dsimp only [NumProfile] at hnum'
  obtain ⟨-, -, -, -, h5, -, h7, h8, h9⟩ := hnum'
  let Cv : Fin N → Fin N → Phase × ℝ := fun i k =>
    clipImpulse (shellEll δ N late sh.r) (B*(spacingD N)^2) (impulseAtEnd δ σ N back f φ a b (Z i) (Z k))
  have hc : ∀ i : Fin N, coefficient δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b Z Finset.univ i
      = ∑ k ∈ Finset.univ.filter (fun k => k ≠ i), Cv i k := fun i => rfl
  have hLHS : ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i ≠ j), costClamp δ N late sh ball φ b (Z i) (Z j)
        (C₁*‖coefficient δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b Z Finset.univ i‖/
          shellEll δ N late sh.r)
      = ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i ≠ j), costClamp δ N late sh ball φ b (Z i) (Z j)
        ((C₁/shellEll δ N late sh.r)*‖∑ k ∈ Finset.univ.filter (fun k => k ≠ i), Cv i k‖) :=
    Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => by
      congr 1
      rw [hc i]
      ring))
  have hfull := positive_full_split S (fun i j x => costClamp δ N late sh ball φ b (Z i) (Z j) x)
    (fun i j => hF.M_mono (Z i) (Z j)) (fun i j x => hF.M_nn (Z i) (Z j) x)
    (C₁/shellEll δ N late sh.r) (div_nonneg hC₁0 hell0) Cv
  rw [hLHS]
  refine hfull.trans ?_
  -- the good colourings
  let good : (Fin N → Bool) → Prop := fun κ =>
    Z ∈ GJ (colourT κ) ∧ Z ∉ sigEvent δ γ₀ η₅ (markLaw f b) (shellGradient δ N late sh f φ b)
      (classCoef δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b κ) κ S ∧
    Z ∉ posEvent δ γ₀ η₆ (markLaw f b) (costClamp δ N late sh ball φ b)
      (classWeight δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b (4*C₁) κ) κ S
  have hwt : ∀ (κ : Fin N → Bool) (i : Fin N), κ i = true →
      (2*(C₁/shellEll δ N late sh.r))*(2*‖∑ k ∈ (colourT κ).filter (fun k => k ≠ i), Cv i k‖)
        = classWeight δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b (4*C₁) κ Z i := by
    intro κ i hi
    unfold classWeight
    rw [if_pos hi]
    have hcf : coefficient δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b Z (colourT κ) i
        = ∑ k ∈ (colourT κ).filter (fun k => k ≠ i), Cv i k := rfl
    rw [hcf]
    ring
  have hgoodP : ∀ κ : Fin N → Bool, good κ →
      ∑ i, ∑ j, (if κ i = true ∧ κ j = false ∧ i ≠ j then
        (fun i j x => if i ∈ S ∧ j ∈ S then costClamp δ N late sh ball φ b (Z i) (Z j) ((2*(C₁/shellEll δ N late sh.r))*x) else 0) i j
          (2*‖∑ k, (if κ k = true ∧ k ≠ i then Cv i k else 0)‖) else 0)
        ≤ spacingD N*(N:ℝ)^((1/6-δ/8)-η₆) := by
    rintro κ ⟨hκ, -, hpos⟩
    refine (le_of_eq (positive_colour_sum_eq S (fun i j x => costClamp δ N late sh ball φ b (Z i) (Z j) x)
      (2*(C₁/shellEll δ N late sh.r)) Cv κ)).trans ?_
    have e : ∑ j ∈ colourF κ ∩ S, ∑ i ∈ colourT κ ∩ S,
        costClamp δ N late sh ball φ b (Z i) (Z j)
          ((2*(C₁/shellEll δ N late sh.r))*(2*‖∑ k ∈ (colourT κ).filter (fun k => k ≠ i), Cv i k‖))
        = ∑ j ∈ colourF κ ∩ S, ∑ i ∈ colourT κ ∩ S,
          costClamp δ N late sh ball φ b (Z i) (Z j)
            (classWeight δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b (4*C₁) κ Z i) :=
      Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i hi => by
        rw [hwt κ i (by simpa [colourT] using (Finset.mem_inter.1 hi).1)]))
    rw [e]
    exact (pos_good_colour δ σ f φ a b back late sh ball B C₁ Cb Kb γ₀ γf η₅ η₆ Bg Bm Cgg BI GJ Z S₀
      hF hP.base hnum (by omega) hell hU hBm hCb hC₁0 hLb κ hκ S hS hpos).le
  have hallP : ∀ κ : Fin N → Bool,
      ∑ i, ∑ j, (if κ i = true ∧ κ j = false ∧ i ≠ j then
        (fun i j x => if i ∈ S ∧ j ∈ S then costClamp δ N late sh ball φ b (Z i) (Z j) ((2*(C₁/shellEll δ N late sh.r))*x) else 0) i j
          (2*‖∑ k, (if κ k = true ∧ k ≠ i then Cv i k else 0)‖) else 0) ≤ (N:ℝ)^10 := by
    intro κ
    refine (le_of_eq (positive_colour_sum_eq S (fun i j x => costClamp δ N late sh ball φ b (Z i) (Z j) x)
      (2*(C₁/shellEll δ N late sh.r)) Cv κ)).trans ?_
    have hY : ∀ i j : Fin N, costClamp δ N late sh ball φ b (Z i) (Z j)
        ((2*(C₁/shellEll δ N late sh.r))*(2*‖∑ k ∈ (colourT κ).filter (fun k => k ≠ i), Cv i k‖))
        ≤ Bm*shellU δ N sh.r*(4*C₁*((N:ℝ)*(shellEll δ N late sh.r+2*(B*(spacingD N)^2)))/shellEll δ N late sh.r)*BI := by
      intro i j
      have hn := sum_norm_le_N ((colourT κ).filter (fun k => k ≠ i)) (Cv i) _ hCc
        (fun k => clip_norm_le_cap _ _ hell0 hBd _)
      have hs0 : 0 ≤ (2*(C₁/shellEll δ N late sh.r))*(2*‖∑ k ∈ (colourT κ).filter (fun k => k ≠ i), Cv i k‖) :=
        mul_nonneg hK2 (mul_nonneg (by norm_num) (norm_nonneg _))
      have hsle : (2*(C₁/shellEll δ N late sh.r))*(2*‖∑ k ∈ (colourT κ).filter (fun k => k ≠ i), Cv i k‖)
          ≤ 4*C₁*((N:ℝ)*(shellEll δ N late sh.r+2*(B*(spacingD N)^2)))/shellEll δ N late sh.r := by
        calc (2*(C₁/shellEll δ N late sh.r))*(2*‖∑ k ∈ (colourT κ).filter (fun k => k ≠ i), Cv i k‖)
            = (4*(C₁/shellEll δ N late sh.r))*‖∑ k ∈ (colourT κ).filter (fun k => k ≠ i), Cv i k‖ := by ring
          _ ≤ (4*(C₁/shellEll δ N late sh.r))*((N:ℝ)*(shellEll δ N late sh.r+2*(B*(spacingD N)^2))) :=
              mul_le_mul_of_nonneg_left hn (mul_nonneg (by norm_num) (div_nonneg hC₁0 hell0))
          _ = 4*C₁*((N:ℝ)*(shellEll δ N late sh.r+2*(B*(spacingD N)^2)))/shellEll δ N late sh.r := by ring
      have hBU : 0 ≤ Bm*shellU δ N sh.r := mul_nonneg hBm hU
      calc costClamp δ N late sh ball φ b (Z i) (Z j)
            ((2*(C₁/shellEll δ N late sh.r))*(2*‖∑ k ∈ (colourT κ).filter (fun k => k ≠ i), Cv i k‖))
          ≤ Bm*shellU δ N sh.r*((2*(C₁/shellEll δ N late sh.r))*(2*‖∑ k ∈ (colourT κ).filter (fun k => k ≠ i), Cv i k‖))
              *shellVisit δ N late sh.r ball φ b (Z i) (Z j) := hF.M_lin (Z i) (Z j) _ hs0
        _ ≤ Bm*shellU δ N sh.r*((2*(C₁/shellEll δ N late sh.r))*(2*‖∑ k ∈ (colourT κ).filter (fun k => k ≠ i), Cv i k‖))*BI :=
            mul_le_mul_of_nonneg_left (hF.I_bd _ _) (mul_nonneg hBU hs0)
        _ ≤ Bm*shellU δ N sh.r*(4*C₁*((N:ℝ)*(shellEll δ N late sh.r+2*(B*(spacingD N)^2)))/shellEll δ N late sh.r)*BI :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsle hBU) hBI0
    have hY0 : 0 ≤ Bm*shellU δ N sh.r*(4*C₁*((N:ℝ)*(shellEll δ N late sh.r+2*(B*(spacingD N)^2)))/shellEll δ N late sh.r)*BI :=
      mul_nonneg (mul_nonneg (mul_nonneg hBm hU)
        (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC₁0) (mul_nonneg (Nat.cast_nonneg N) hCc)) hell0)) hBI0
    refine (positive_sum_crude S κ (fun i j => costClamp δ N late sh ball φ b (Z i) (Z j)
      ((2*(C₁/shellEll δ N late sh.r))*(2*‖∑ k ∈ (colourT κ).filter (fun k => k ≠ i), Cv i k‖)))
      _ (fun i j => hY i j) (fun i j => hF.M_nn _ _ _) hY0).trans ?_
    exact h7
  have hbad : ((Finset.univ.filter (fun κ : Fin N → Bool => ¬ good κ)).card : ℝ)
      ≤ (2*(N:ℝ)^(-100:ℤ))*2^N := by
    have h := bad_card_le good (fun κ => Z ∉ GJ (colourT κ))
      (fun κ => Z ∈ sigEvent δ γ₀ η₅ (markLaw f b) (shellGradient δ N late sh f φ b)
        (classCoef δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b κ) κ S ∨
        Z ∈ posEvent δ γ₀ η₆ (markLaw f b) (costClamp δ N late sh ball φ b)
        (classWeight δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b (4*C₁) κ) κ S)
      (fun κ hκ => by
        by_cases hz1 : Z ∈ GJ (colourT κ)
        · by_cases hz2 : Z ∈ sigEvent δ γ₀ η₅ (markLaw f b) (shellGradient δ N late sh f φ b)
            (classCoef δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b κ) κ S
          · exact Or.inr (Or.inl hz2)
          · by_cases hz3 : Z ∈ posEvent δ γ₀ η₆ (markLaw f b) (costClamp δ N late sh ball φ b)
              (classWeight δ σ back (shellEll δ N late sh.r) (B*(spacingD N)^2) f φ a b (4*C₁) κ) κ S
            · exact Or.inr (Or.inr hz3)
            · exact (hκ ⟨hz1, hz2, hz3⟩).elim
        · exact Or.inl hz1)
      ((N:ℝ)^(-100:ℤ)*2^N) hP.gj (hP.cols S hlist)
    exact h.trans (le_of_eq (by ring))
  have hmonoMc : ∀ i j : Fin N, Monotone (fun x : ℝ =>
      if i ∈ S ∧ j ∈ S then costClamp δ N late sh ball φ b (Z i) (Z j) ((2*(C₁/shellEll δ N late sh.r))*x) else 0) := by
    intro i j x y hxy
    dsimp only
    split_ifs
    · exact hF.M_mono (Z i) (Z j) (mul_le_mul_of_nonneg_left hxy hK2)
    · exact le_rfl
  have hnnMc : ∀ i j : Fin N, ∀ x : ℝ, 0 ≤ (if i ∈ S ∧ j ∈ S then costClamp δ N late sh ball φ b (Z i) (Z j) ((2*(C₁/shellEll δ N late sh.r))*x) else 0) := by
    intro i j x
    split_ifs
    · exact hF.M_nn _ _ _
    · exact le_rfl
  have hP3 := positive_colour_average hN Cv
    (fun i j x => if i ∈ S ∧ j ∈ S then costClamp δ N late sh ball φ b (Z i) (Z j) ((2*(C₁/shellEll δ N late sh.r))*x) else 0)
    hmonoMc hnnMc good (spacingD N*(N:ℝ)^((1/6-δ/8)-η₆)) ((N:ℝ)^10) (2*(N:ℝ)^(-100:ℤ))
    (by unfold spacingD; positivity) (by positivity) (by positivity) hgoodP hallP (by convert hbad)
  rw [thresh_split δ hNpos η₆] at hP3
  have hP2a : ∀ i j : Fin N, costClamp δ N late sh ball φ b (Z i) (Z j) ((2*(C₁/shellEll δ N late sh.r))*‖Cv i j‖)
      ≤ (2*C₁*Bm)*((shellU δ N sh.r/shellEll δ N late sh.r)*shellVisit δ N late sh.r ball φ b (Z i) (Z j)*‖Cv i j‖) := by
    intro i j
    have hs0 : 0 ≤ (2*(C₁/shellEll δ N late sh.r))*‖Cv i j‖ :=
      mul_nonneg hK2 (norm_nonneg _)
    calc costClamp δ N late sh ball φ b (Z i) (Z j) ((2*(C₁/shellEll δ N late sh.r))*‖Cv i j‖)
        ≤ Bm*shellU δ N sh.r*((2*(C₁/shellEll δ N late sh.r))*‖Cv i j‖)*shellVisit δ N late sh.r ball φ b (Z i) (Z j) :=
          hF.M_lin (Z i) (Z j) _ hs0
      _ = (2*C₁*Bm)*((shellU δ N sh.r/shellEll δ N late sh.r)*shellVisit δ N late sh.r ball φ b (Z i) (Z j)*‖Cv i j‖) := by
          ring
  have hFnn2 : ∀ i j : Fin N, 0 ≤ (2*C₁*Bm)*((shellU δ N sh.r/shellEll δ N late sh.r)*shellVisit δ N late sh.r ball φ b (Z i) (Z j)*‖Cv i j‖) :=
    fun i j => mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hC₁0) hBm)
      (mul_nonneg (mul_nonneg hUe (hF.I_nn _ _)) (norm_nonneg _))
  have hP2 : ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i ≠ j), costClamp δ N late sh ball φ b (Z i) (Z j) ((2*(C₁/shellEll δ N late sh.r))*‖Cv i j‖)
      ≤ (2*C₁*Bm)*∑ i ∈ S₀, ∑ j ∈ S₀.filter (fun j => j ≠ i),
        (shellU δ N sh.r/shellEll δ N late sh.r)*shellVisit δ N late sh.r ball φ b (Z i) (Z j)*‖Cv i j‖ :=
    ((Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hP2a i j))).trans
      ((rep_sum_le S S₀ hS (fun i j => (2*C₁*Bm)*((shellU δ N sh.r/shellEll δ N late sh.r)*shellVisit δ N late sh.r ball φ b (Z i) (Z j)*‖Cv i j‖)) hFnn2).trans
        (le_of_eq (sum2_mul S₀ (2*C₁*Bm) (fun i j => (shellU δ N sh.r/shellEll δ N late sh.r)*shellVisit δ N late sh.r ball φ b (Z i) (Z j)*‖Cv i j‖)))))
  have hR0 : 0 ≤ ∑ i ∈ S₀, ∑ j ∈ S₀.filter (fun j => j ≠ i),
      (shellU δ N sh.r/shellEll δ N late sh.r)*shellVisit δ N late sh.r ball φ b (Z i) (Z j)*‖Cv i j‖ :=
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
      mul_nonneg (mul_nonneg hUe (hF.I_nn _ _)) (norm_nonneg _)))
  have hRW : ∑ i ∈ S₀, ∑ j ∈ S₀.filter (fun j => j ≠ i),
      (shellU δ N sh.r/shellEll δ N late sh.r)*shellVisit δ N late sh.r ball φ b (Z i) (Z j)*‖Cv i j‖
      ≤ Cb*logScale N^Kb*((spacingD N*(lagEnd δ N late)^2+radiusR δ N+avgTau δ N*spacingD N/radiusR δ N)+
        likelihoodScale δ N*(shellU δ N sh.r/shellEll δ N late sh.r*(1+shellMass δ N late sh.r)*
        (shellEll δ N late sh.r+B*(spacingD N)^2))) := hP.base.rep
  have hW0 := hR0.trans hRW
  have s1 := mul_le_mul_of_nonneg_left hRW (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hC₁0) hBm)
  have s2 := mul_nonneg hBg hW0
  linarith [hP3, hP2, s1, s2, h5, h9]

end RepulsiveChaos.VariationAssembly
