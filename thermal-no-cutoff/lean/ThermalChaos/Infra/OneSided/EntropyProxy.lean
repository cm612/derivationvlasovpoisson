module
public import ThermalChaos.Infra.OneSided.Entropy
public import ThermalChaos.Infra.OneSidedDefs

@[expose] public section
namespace ThermalChaos.OneSidedProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

universe u

/-! ## OF4 helpers: scalar exponential inequality -/

theorem of_exp_pair_aux {s a b : ℝ} (_hs : 0 < s) (hba : b ≤ a) :
    (Real.exp (s * a) - Real.exp (s * b)) * (a - b) ≤
      s * (Real.exp (s * a) * (max (a - b) 0) ^ 2 + Real.exp (s * b) * (max (b - a) 0) ^ 2) := by
  have e1 : Real.exp (s * b) = Real.exp (s * a) * Real.exp (-(s * (a - b))) := by
    rw [← Real.exp_add]; congr 1; ring
  have e2 := Real.add_one_le_exp (-(s * (a - b)))
  have hpos := Real.exp_pos (s * a)
  have h3 : Real.exp (s * a) * (1 - s * (a - b)) ≤ Real.exp (s * b) := by
    rw [e1]; exact mul_le_mul_of_nonneg_left (by linarith) hpos.le
  have hk : Real.exp (s * a) - Real.exp (s * b) ≤ Real.exp (s * a) * (s * (a - b)) := by
    nlinarith [h3]
  have hd : 0 ≤ a - b := by linarith
  have hmax1 : max (a - b) 0 = a - b := max_eq_left hd
  have hmax2 : max (b - a) 0 = 0 := max_eq_right (by linarith)
  rw [hmax1, hmax2]
  nlinarith [mul_le_mul_of_nonneg_right hk hd]

theorem of_exp_pair {s a b : ℝ} (hs : 0 < s) :
    (Real.exp (s * a) - Real.exp (s * b)) * (a - b) ≤
      s * (Real.exp (s * a) * (max (a - b) 0) ^ 2 + Real.exp (s * b) * (max (b - a) 0) ^ 2) := by
  rcases le_total b a with h | h
  · exact of_exp_pair_aux hs h
  · have key := of_exp_pair_aux hs h
    have e1 : (Real.exp (s * a) - Real.exp (s * b)) * (a - b) =
        (Real.exp (s * b) - Real.exp (s * a)) * (b - a) := by ring
    have e2 : s * (Real.exp (s * a) * (max (a - b) 0) ^ 2 + Real.exp (s * b) * (max (b - a) 0) ^ 2) =
        s * (Real.exp (s * b) * (max (b - a) 0) ^ 2 + Real.exp (s * a) * (max (a - b) 0) ^ 2) := by ring
    rw [e1, e2]; exact key

theorem of_maxsq_bd (d B : ℝ) (hB : 0 ≤ B) (hd : |d| ≤ B) : |max d 0 ^ 2| ≤ B ^ 2 := by
  have h0 : 0 ≤ max d 0 := le_max_right d 0
  have h1 : max d 0 ≤ B := max_le (le_trans (le_abs_self d) hd) hB
  rw [abs_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ h0 h1 2

/-- OF4. One-coordinate bound for the exponential (frozen-free blueprint statement). -/
theorem of_exp_coordinate {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
    (G : α → ℝ) (hG : Measurable G) (M : ℝ) (hM : ∀ x, 0 ≤ G x ∧ G x ≤ M) (s : ℝ) (hs : 0 < s) :
    entropyFunctional ν (fun x => Real.exp (s * G x)) ≤
      s ^ 2 * ∫ x, Real.exp (s * G x) * ∫ x', (max (G x - G x') 0) ^ 2 ∂ν ∂ν := by
  have hGb : ∀ x, |G x| ≤ |M| := fun x =>
    abs_le.2 ⟨by linarith [(hM x).1, abs_nonneg M], by linarith [(hM x).2, le_abs_self M]⟩
  have hK0 : 0 ≤ Real.exp (s * |M|) := (Real.exp_pos _).le
  have hexb : ∀ x, |Real.exp (s * G x)| ≤ Real.exp (s * |M|) := fun x => by
    rw [abs_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hGb x)) hs.le)
  have hdiff : ∀ x x' : α, |G x - G x'| ≤ 2 * |M| := fun x x' => by
    have := abs_sub (G x) (G x'); linarith [hGb x, hGb x']
  have he_m : Measurable (fun x => Real.exp (s * G x)) := Real.measurable_exp.comp (hG.const_mul s)
  have hGi : Integrable G ν := of_int_bdd ν hG |M| hGb
  have hfi : Integrable (fun x => Real.exp (s * G x)) ν := of_int_bdd ν he_m _ hexb
  obtain ⟨U, hU⟩ : ∃ U : α × α → ℝ, U = fun p => Real.exp (s * G p.1) * (G p.1 - G p.2) := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : α × α → ℝ,
      V = fun p => Real.exp (s * G p.1) * (max (G p.1 - G p.2) 0) ^ 2 := ⟨_, rfl⟩
  have hUm : Measurable U := by
    rw [hU]; exact (he_m.comp measurable_fst).mul ((hG.comp measurable_fst).sub (hG.comp measurable_snd))
  have hVm : Measurable V := by
    rw [hV]; exact (he_m.comp measurable_fst).mul
      ((((hG.comp measurable_fst).sub (hG.comp measurable_snd)).max measurable_const).pow_const 2)
  have hUb : ∀ p, |U p| ≤ Real.exp (s * |M|) * (2 * |M|) := fun p => by
    rw [hU]; exact of_mul_bd (hexb p.1) (hdiff p.1 p.2) hK0
  have hVb : ∀ p, |V p| ≤ Real.exp (s * |M|) * (2 * |M|) ^ 2 := fun p => by
    rw [hV]; exact of_mul_bd (hexb p.1) (of_maxsq_bd _ _ (by positivity) (hdiff p.1 p.2)) hK0
  have hUi : Integrable U (ν.prod ν) := of_int_bdd _ hUm _ hUb
  have hVi : Integrable V (ν.prod ν) := of_int_bdd _ hVm _ hVb
  have hUsi : Integrable (fun p => U p.swap) (ν.prod ν) :=
    of_int_bdd _ (hUm.comp measurable_swap) _ (fun p => hUb p.swap)
  have hVsi : Integrable (fun p => V p.swap) (ν.prod ν) :=
    of_int_bdd _ (hVm.comp measurable_swap) _ (fun p => hVb p.swap)
  have hUs : ∫ p, U p.swap ∂(ν.prod ν) = ∫ p, U p ∂(ν.prod ν) := integral_prod_swap U
  have hVs : ∫ p, V p.swap ∂(ν.prod ν) = ∫ p, V p ∂(ν.prod ν) := integral_prod_swap V
  -- Step A: T ≤ s * T2
  have hA : ∫ p, U p ∂(ν.prod ν) ≤ s * ∫ p, V p ∂(ν.prod ν) := by
    have hI1 : Integrable (fun p => U p + U p.swap) (ν.prod ν) := hUi.add hUsi
    have hI2 : Integrable (fun p => s * (V p + V p.swap)) (ν.prod ν) := (hVi.add hVsi).const_mul s
    have hpt : ∀ p : α × α, U p + U p.swap ≤ s * (V p + V p.swap) := by
      intro p
      have e1 : U p + U p.swap = (Real.exp (s * G p.1) - Real.exp (s * G p.2)) * (G p.1 - G p.2) := by
        simp only [hU, Prod.fst_swap, Prod.snd_swap]; ring
      have e2 : s * (V p + V p.swap) = s * (Real.exp (s * G p.1) * (max (G p.1 - G p.2) 0) ^ 2 +
          Real.exp (s * G p.2) * (max (G p.2 - G p.1) 0) ^ 2) := by
        simp only [hV, Prod.fst_swap, Prod.snd_swap]
      rw [e1, e2]
      exact of_exp_pair hs
    have hmono := integral_mono hI1 hI2 hpt
    rw [integral_const_mul, integral_add hUi hUsi, integral_add hVi hVsi, hUs, hVs] at hmono
    linarith
  -- Step B: Ent ≤ s * T
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = ∫ x, Real.exp (s * G x) ∂ν := ⟨_, rfl⟩
  obtain ⟨EG, hEG⟩ : ∃ EG, EG = ∫ x, G x ∂ν := ⟨_, rfl⟩
  obtain ⟨Eg, hEg⟩ : ∃ Eg, Eg = ∫ x, Real.exp (s * G x) * G x ∂ν := ⟨_, rfl⟩
  have hZ0 : 0 ≤ Z := by rw [hZ]; exact integral_nonneg (fun x => (Real.exp_pos _).le)
  have hzero : ∫ x, (G x - EG) ∂ν = 0 := by
    rw [integral_sub hGi (integrable_const _), ← hEG]; simp
  have htan : ∀ x, Real.exp (s * EG) * (1 + s * (G x - EG)) ≤ Real.exp (s * G x) := fun x => by
    have h := Real.add_one_le_exp (s * (G x - EG))
    have e : Real.exp (s * G x) = Real.exp (s * EG) * Real.exp (s * (G x - EG)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [e]; exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
  have hZlow : Real.exp (s * EG) ≤ Z := by
    have hA1 : Integrable (fun x => s * (G x - EG)) ν := (hGi.sub (integrable_const EG)).const_mul s
    have hB1 : Integrable (fun x => 1 + s * (G x - EG)) ν := (integrable_const (1 : ℝ)).add hA1
    have hint1 : Integrable (fun x => Real.exp (s * EG) * (1 + s * (G x - EG))) ν := hB1.const_mul _
    have hm := integral_mono hint1 hfi htan
    have hB : ∫ x, (1 + s * (G x - EG)) ∂ν = 1 := by
      rw [integral_add (integrable_const _) hA1, integral_const_mul, hzero]; simp
    have heq : ∫ x, Real.exp (s * EG) * (1 + s * (G x - EG)) ∂ν = Real.exp (s * EG) := by
      rw [integral_const_mul, hB, mul_one]
    rw [hZ]; linarith
  have hlogZ : s * EG ≤ Real.log Z := by
    have := Real.log_le_log (Real.exp_pos _) hZlow
    rwa [Real.log_exp] at this
  have hZlog : Z * (s * EG) ≤ Z * Real.log Z := mul_le_mul_of_nonneg_left hlogZ hZ0
  have hfl : ∫ x, Real.exp (s * G x) * Real.log (Real.exp (s * G x)) ∂ν = s * Eg := by
    simp only [Real.log_exp]
    rw [hEg, ← integral_const_mul]
    congr 1; funext x; ring
  have ia : Integrable (fun p : α × α => Real.exp (s * G p.1) * G p.1) (ν.prod ν) :=
    of_int_bdd _ ((he_m.comp measurable_fst).mul (hG.comp measurable_fst)) (Real.exp (s * |M|) * |M|)
      (fun p => of_mul_bd (hexb p.1) (hGb p.1) hK0)
  have ib : Integrable (fun p : α × α => Real.exp (s * G p.1) * G p.2) (ν.prod ν) :=
    of_int_bdd _ ((he_m.comp measurable_fst).mul (hG.comp measurable_snd)) (Real.exp (s * |M|) * |M|)
      (fun p => of_mul_bd (hexb p.1) (hGb p.2) hK0)
  have hT : ∫ p, U p ∂(ν.prod ν) = Eg - Z * EG := by
    have h1 : ∫ p, U p ∂(ν.prod ν) = ∫ p, (Real.exp (s * G p.1) * G p.1 - Real.exp (s * G p.1) * G p.2)
        ∂(ν.prod ν) := by
      congr 1; funext p; rw [hU]; ring
    have h2 : ∫ p : α × α, Real.exp (s * G p.1) * G p.1 ∂(ν.prod ν) = Eg := by
      rw [integral_prod _ ia, hEg]; congr 1; funext x; simp
    have h3 : ∫ p : α × α, Real.exp (s * G p.1) * G p.2 ∂(ν.prod ν) = Z * EG := by
      rw [hZ, hEG]; exact integral_prod_mul (fun x => Real.exp (s * G x)) G
    rw [h1, integral_sub ia ib, h2, h3]
  have hEnt : entropyFunctional ν (fun x => Real.exp (s * G x)) ≤ s * ∫ p, U p ∂(ν.prod ν) := by
    rw [hT]
    show (∫ x, Real.exp (s * G x) * Real.log (Real.exp (s * G x)) ∂ν) -
      (∫ x, Real.exp (s * G x) ∂ν) * Real.log (∫ x, Real.exp (s * G x) ∂ν) ≤ s * (Eg - Z * EG)
    rw [hfl, ← hZ]
    nlinarith [hZlog]
  -- the RHS of the statement
  have hT2 : ∫ p, V p ∂(ν.prod ν) =
      ∫ x, Real.exp (s * G x) * ∫ x', (max (G x - G x') 0) ^ 2 ∂ν ∂ν := by
    rw [integral_prod _ hVi]
    congr 1; funext x
    simp only [hV, integral_const_mul]
  calc entropyFunctional ν (fun x => Real.exp (s * G x)) ≤ s * ∫ p, U p ∂(ν.prod ν) := hEnt
    _ ≤ s * (s * ∫ p, V p ∂(ν.prod ν)) := mul_le_mul_of_nonneg_left hA hs.le
    _ = s ^ 2 * ∫ p, V p ∂(ν.prod ν) := by ring
    _ = s ^ 2 * ∫ x, Real.exp (s * G x) * ∫ x', (max (G x - G x') 0) ^ 2 ∂ν ∂ν := by rw [hT2]

/-! ## OF5: resampling lemma and proxy assembly -/

theorem of_resample_map {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
    (n : ℕ) (i : Fin n) :
    ((Measure.pi fun _ : Fin n => ν).prod ν).map (fun q : (Fin n → α) × α => Function.update q.1 i q.2) =
      Measure.pi fun _ : Fin n => ν := by
  symm
  refine Measure.pi_eq (fun s hs => ?_)
  rw [Measure.map_apply (of_update_meas i) (MeasurableSet.univ_pi hs)]
  have hpre : (fun q : (Fin n → α) × α => Function.update q.1 i q.2) ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi (Function.update s i Set.univ)) ×ˢ (s i) := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun j => ?_, ?_⟩
      · by_cases hj : j = i
        · subst hj; simp
        · simpa [Function.update_of_ne hj] using h j
      · simpa using h i
    · rintro ⟨h1, h2⟩ j
      by_cases hj : j = i
      · subst hj; simpa using h2
      · simpa [Function.update_of_ne hj] using h1 j
  rw [hpre, Measure.prod_prod, Measure.pi_pi]
  have hfun : (fun j => ν (Function.update s i Set.univ j)) =
      Function.update (fun j => ν (s j)) i (ν Set.univ) := by
    funext j
    by_cases h : j = i
    · subst h; simp
    · simp [Function.update_of_ne h]
  rw [hfun, Finset.prod_update_of_mem (Finset.mem_univ i), measure_univ, one_mul,
    Finset.sdiff_singleton_eq_erase, ← Finset.mul_prod_erase Finset.univ (fun x => ν (s x)) (Finset.mem_univ i)]
  ring

theorem of_resample_int {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν]
    (n : ℕ) (i : Fin n) (H : (Fin n → α) → ℝ) (hH : Measurable H) (C : ℝ) (hC : ∀ X, |H X| ≤ C) :
    ∫ X, (∫ y, H (Function.update X i y) ∂ν) ∂(Measure.pi fun _ : Fin n => ν) =
      ∫ X, H X ∂(Measure.pi fun _ : Fin n => ν) := by
  have hφ : Measurable (fun q : (Fin n → α) × α => Function.update q.1 i q.2) := of_update_meas i
  have hint : Integrable (fun q : (Fin n → α) × α => H (Function.update q.1 i q.2))
      ((Measure.pi fun _ : Fin n => ν).prod ν) :=
    of_int_bdd _ (hH.comp hφ) C (fun q => hC _)
  calc ∫ X, (∫ y, H (Function.update X i y) ∂ν) ∂(Measure.pi fun _ : Fin n => ν)
      = ∫ q, H (Function.update q.1 i q.2) ∂((Measure.pi fun _ : Fin n => ν).prod ν) :=
        (integral_prod _ hint).symm
    _ = ∫ X, H X ∂(((Measure.pi fun _ : Fin n => ν).prod ν).map
          (fun q : (Fin n → α) × α => Function.update q.1 i q.2)) :=
        (integral_map hφ.aemeasurable hH.aestronglyMeasurable).symm
    _ = ∫ X, H X ∂(Measure.pi fun _ : Fin n => ν) := by rw [of_resample_map ν n i]

theorem of_proxy_assembly {α : Type u} [MeasurableSpace α] (ν : Measure α) [IsProbabilityMeasure ν] (n : ℕ)
    (F : (Fin n → α) → ℝ) (hFm : Measurable F) (M : ℝ) (hF : ∀ X, 0 ≤ F X ∧ F X ≤ M) (s : ℝ) (hs : 0 < s)
    (htens : ∀ Y : (Fin n → α) → ℝ, Measurable Y → ∀ a A : ℝ, 0 < a → (∀ X, a ≤ Y X ∧ Y X ≤ A) →
      entropyFunctional (Measure.pi fun _ : Fin n => ν) Y ≤
        ∑ i, ∫ X, entropyFunctional ν (fun y => Y (Function.update X i y)) ∂(Measure.pi fun _ : Fin n => ν)) :
    entropyFunctional (Measure.pi fun _ : Fin n => ν) (fun X => Real.exp (s * F X)) ≤
      s ^ 2 * (∫ X, Real.exp (s * F X) * replacementProxy ν F X ∂(Measure.pi fun _ : Fin n => ν)) := by
  have hGb : ∀ Z, |F Z| ≤ |M| := fun Z =>
    abs_le.2 ⟨by linarith [(hF Z).1, abs_nonneg M], by linarith [(hF Z).2, le_abs_self M]⟩
  have hexpb : ∀ Z, |Real.exp (s * F Z)| ≤ Real.exp (s * |M|) := fun Z => by
    rw [abs_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hGb Z)) hs.le)
  have hup : ∀ (i : Fin n) (X : Fin n → α), Measurable (fun y : α => Function.update X i y) :=
    fun i X => (of_update_meas i).comp (measurable_const.prodMk measurable_id)
  have hYm : Measurable (fun X => Real.exp (s * F X)) := Real.measurable_exp.comp (hFm.const_mul s)
  -- the per-coordinate kernel
  obtain ⟨Hf, hHf⟩ : ∃ Hf : Fin n → (Fin n → α) → ℝ, ∀ i Z, Hf i Z =
      ∫ y', Real.exp (s * F Z) * (max (F Z - F (Function.update Z i y')) 0) ^ 2 ∂ν :=
    ⟨fun i Z => ∫ y', Real.exp (s * F Z) * (max (F Z - F (Function.update Z i y')) 0) ^ 2 ∂ν,
      fun _ _ => rfl⟩
  have hg : ∀ i : Fin n, Measurable (fun q : (Fin n → α) × α =>
      Real.exp (s * F q.1) * (max (F q.1 - F (Function.update q.1 i q.2)) 0) ^ 2) := by
    intro i
    have h1 : Measurable (fun q : (Fin n → α) × α => F q.1) := hFm.comp measurable_fst
    have h2 : Measurable (fun q : (Fin n → α) × α => F (Function.update q.1 i q.2)) :=
      hFm.comp (of_update_meas i)
    exact (Real.measurable_exp.comp (h1.const_mul s)).mul (((h1.sub h2).max measurable_const).pow_const 2)
  have hHfm : ∀ i, Measurable (Hf i) := by
    intro i
    have := of_marg_snd_meas ν _ (hg i)
    have e : Hf i = fun Z => ∫ y', Real.exp (s * F Z) * (max (F Z - F (Function.update Z i y')) 0) ^ 2 ∂ν :=
      funext fun Z => hHf i Z
    rw [e]; exact this
  have hHb : ∀ i Z, |Hf i Z| ≤ Real.exp (s * |M|) * |M| ^ 2 := by
    intro i Z
    rw [hHf]
    refine of_int_const_bd ν _ _ (fun y' => ?_)
    have hd : |F Z - F (Function.update Z i y')| ≤ |M| := abs_le.2 ⟨by
        linarith [(hF Z).1, (hF (Function.update Z i y')).2, le_abs_self M],
      by linarith [(hF Z).2, (hF (Function.update Z i y')).1, le_abs_self M]⟩
    exact of_mul_bd (hexpb Z) (of_maxsq_bd _ _ (abs_nonneg M) hd) (Real.exp_pos _).le
  have hHint : ∀ i, Integrable (Hf i) (Measure.pi fun _ : Fin n => ν) := fun i =>
    of_int_bdd _ (hHfm i) _ (fun Z => hHb i Z)
  -- the identity between the kernel and the resampled form
  have hKeq : ∀ (i : Fin n) (X : Fin n → α) (y : α),
      Real.exp (s * F (Function.update X i y)) *
        ∫ y', (max (F (Function.update X i y) - F (Function.update X i y')) 0) ^ 2 ∂ν =
        Hf i (Function.update X i y) := by
    intro i X y
    simp only [hHf, Function.update_idem, integral_const_mul]
  -- per-coordinate bound
  have hper : ∀ i : Fin n,
      ∫ X, entropyFunctional ν (fun y => Real.exp (s * F (Function.update X i y))) ∂(Measure.pi fun _ : Fin n => ν)
        ≤ s ^ 2 * ∫ X, Hf i X ∂(Measure.pi fun _ : Fin n => ν) := by
    intro i
    have hHupd : Measurable (fun q : (Fin n → α) × α => Hf i (Function.update q.1 i q.2)) :=
      (hHfm i).comp (of_update_meas i)
    have hRint : Integrable (fun X => ∫ y, Hf i (Function.update X i y) ∂ν)
        (Measure.pi fun _ : Fin n => ν) :=
      of_int_bdd _ (of_marg_snd_meas ν _ hHupd) (Real.exp (s * |M|) * |M| ^ 2)
        (fun X => of_int_const_bd ν _ _ (fun y => hHb i _))
    have hHm : Measurable (fun q : (Fin n → α) × α => Real.exp (s * F (Function.update q.1 i q.2))) :=
      Real.measurable_exp.comp ((hFm.comp (of_update_meas i)).const_mul s)
    have hLint : Integrable (fun X => entropyFunctional ν (fun y => Real.exp (s * F (Function.update X i y))))
        (Measure.pi fun _ : Fin n => ν) :=
      of_ent_int _ ν (fun q : (Fin n → α) × α => Real.exp (s * F (Function.update q.1 i q.2))) hHm 1
        (Real.exp (s * M)) one_pos (fun q => ⟨Real.one_le_exp (mul_nonneg hs.le (hF _).1),
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hF _).2 hs.le)⟩)
    have hpt : ∀ X : Fin n → α, entropyFunctional ν (fun y => Real.exp (s * F (Function.update X i y))) ≤
        s ^ 2 * ∫ y, Hf i (Function.update X i y) ∂ν := by
      intro X
      have h := of_exp_coordinate ν (fun y => F (Function.update X i y)) (hFm.comp (hup i X)) M
        (fun y => hF _) s hs
      refine h.trans (le_of_eq ?_)
      congr 1
      congr 1
      funext y
      exact hKeq i X y
    calc ∫ X, entropyFunctional ν (fun y => Real.exp (s * F (Function.update X i y)))
          ∂(Measure.pi fun _ : Fin n => ν)
        ≤ ∫ X, s ^ 2 * ∫ y, Hf i (Function.update X i y) ∂ν ∂(Measure.pi fun _ : Fin n => ν) :=
          integral_mono hLint (hRint.const_mul _) hpt
      _ = s ^ 2 * ∫ X, ∫ y, Hf i (Function.update X i y) ∂ν ∂(Measure.pi fun _ : Fin n => ν) :=
          integral_const_mul _ _
      _ = s ^ 2 * ∫ X, Hf i X ∂(Measure.pi fun _ : Fin n => ν) := by
          rw [of_resample_int ν n i (Hf i) (hHfm i) _ (fun X => hHb i X)]
  have h1 := htens (fun X => Real.exp (s * F X)) hYm 1 (Real.exp (s * M)) one_pos (fun X =>
    ⟨Real.one_le_exp (mul_nonneg hs.le (hF X).1),
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hF X).2 hs.le)⟩)
  have hpw : ∀ X, ∑ i, Hf i X = Real.exp (s * F X) * replacementProxy ν F X := by
    intro X
    rw [replacementProxy, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hHf, integral_const_mul]
  have hsumeq : ∫ X, ∑ i, Hf i X ∂(Measure.pi fun _ : Fin n => ν) =
      ∫ X, Real.exp (s * F X) * replacementProxy ν F X ∂(Measure.pi fun _ : Fin n => ν) :=
    integral_congr_ae (Filter.Eventually.of_forall hpw)
  calc entropyFunctional (Measure.pi fun _ : Fin n => ν) (fun X => Real.exp (s * F X))
      ≤ ∑ i, ∫ X, entropyFunctional ν (fun y => Real.exp (s * F (Function.update X i y)))
          ∂(Measure.pi fun _ : Fin n => ν) := h1
    _ ≤ ∑ i, s ^ 2 * ∫ X, Hf i X ∂(Measure.pi fun _ : Fin n => ν) :=
        Finset.sum_le_sum (fun i _ => hper i)
    _ = s ^ 2 * ∫ X, ∑ i, Hf i X ∂(Measure.pi fun _ : Fin n => ν) := by
        rw [← Finset.mul_sum, ← integral_finsetSum Finset.univ (fun i _ => hHint i)]
    _ = s ^ 2 * (∫ X, Real.exp (s * F X) * replacementProxy ν F X ∂(Measure.pi fun _ : Fin n => ν)) := by
        rw [hsumeq]

/-- P4: one-sided conditional covariance bound (frozen conclusion of `entropy_proxy`). -/
theorem entropy_proxy_proof {α : Type u} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] (n : ℕ)
    (F : (Fin n → α) → ℝ) (hFm : Measurable F) (M : ℝ)
    (hF : ∀ X, 0 ≤ F X ∧ F X ≤ M) (s : ℝ) (hs : 0 < s) :
    entropyFunctional (Measure.pi fun _ : Fin n => ν) (fun X => Real.exp (s*F X)) ≤
      s^2 * (∫ X, Real.exp (s*F X)*replacementProxy ν F X
        ∂(Measure.pi fun _ : Fin n => ν)) :=
  of_proxy_assembly ν n F hFm M hF s hs
    (fun Y hYm a A ha hY => entropy_tensorisation_proof ν n Y hYm a A ha hY)

end ThermalChaos.OneSidedProofs
