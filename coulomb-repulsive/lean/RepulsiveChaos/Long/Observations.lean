module
public import RepulsiveChaos.Fast.Passages
public import RepulsiveChaos.Long.ForceBounds

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal
open Classical

/-- Full repulsive dynamics underlying a fixed selected set. The exterior of
the selection is the actual force from labels outside the embedding. -/
structure FullStress {n : ℕ} (p : StressParams) (a : StressPaths n) where
  paths : StressPaths p.N
  embed : Fin n ↪ Fin p.N

def FullStress.Valid {n : ℕ} (p : StressParams) (a : StressPaths n)
    (full : FullStress p a) : Prop :=
  (∀ i, ContinuousOn (fun t => full.paths.x t i) (Icc 0 p.T) ∧
    ContinuousOn (fun t => full.paths.v t i) (Icc 0 p.T)) ∧
  ∀ t ∈ Icc 0 p.T,
    (∀ i j : Fin p.N, i ≠ j → 0 < relR full.paths t i j) ∧
    (∀ i : Fin p.N, full.paths.f t i=0 ∧
      HasDerivWithinAt (fun u => full.paths.x u i) (full.paths.v t i) (Icc 0 p.T) t ∧
      full.paths.v t i=full.paths.v 0 i+(∫ u in Icc 0 t, dimAccel p full.paths u i)) ∧
    ∀ i, a.x t i=full.paths.x t (full.embed i) ∧ a.v t i=full.paths.v t (full.embed i) ∧
      a.f t i=∑ j ∈ Finset.univ.filter (fun j => j ∉ Set.range full.embed),
        dimForce p (relR full.paths t (full.embed i) j) • relN full.paths t (full.embed i) j

noncomputable def tentEta (p : StressParams) : ℝ := (logScale p.N)^(-8:ℝ)
noncomputable def negativeLimit (p : StressParams) : ℝ := (logScale p.N)⁻¹
noncomputable def longTheta : ℝ := 1/200
noncomputable def obsKappa : ℝ := longTheta/256

noncomputable def tent (t h u : ℝ) : ℝ := max 0 (h-|u-t|)

noncomputable def prefixLocalM {n : ℕ} (a : StressPaths n) (H s τ : ℝ) (i : Fin n) : ℝ :=
  if τ ∈ Icc 0 (H*s) then localCountM a H τ i else 0

noncomputable def prefixFullM {n : ℕ} (p : StressParams) (a : StressPaths n)
    (full : FullStress p a) (H s τ : ℝ) (i : Fin n) : ℝ :=
  if τ ∈ Icc 0 (H*s) then localCountM full.paths H τ (full.embed i) else 0

noncomputable def tentHeight {n : ℕ} (p : StressParams) (a : StressPaths n)
    (H s t : ℝ) (i : Fin n) : ℝ :=
  sSup {h | 0 ≤ h ∧ ell p H*h^2 ≤ tentEta p ∧
    ell p H*(∫ u, tent t h u*prefixLocalM a H s u i) ≤ tentEta p}

noncomputable def longPassage {n : ℕ} (p : StressParams) (a : StressPaths n)
    (H s : ℝ) (i : Fin n) (e : ℝ × ℝ) : Prop :=
  e.2-e.1 ≥ longTheta*sSup ((fun t => tentHeight p a H s t i) '' Icc e.1 e.2)

def negativeTentBudget {n : ℕ} (p : StressParams) (a : StressPaths n)
    (full : FullStress p a) (H s rho : ℝ) : Prop :=
  ∀ (i j : Fin n) (e : ℝ × ℝ), i < j →
    retainedExcursion a H s rho i j e → longPassage p a H s i e →
    ∀ t ∈ Icc e.1 e.2,
      ell p H*(∫ u, tent t (tentHeight p a H s t i) u*prefixFullM p a full H s u i) ≤
        negativeLimit p

theorem scaledR_nonneg {n : ℕ} (a : StressPaths n) (H τ : ℝ) (i j : Fin n) :
    0 ≤ scaledR a H τ i j := by
  unfold scaledR relR
  exact norm_nonneg _

theorem scaledR_continuousOn {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s : ℝ) (hH : 0 < H) (hs : s ∈ Icc 0 p.T) (i j : Fin n) :
    ContinuousOn (fun u => scaledR a H u i j) (Icc 0 (H*s)) := by
  have hmaps : MapsTo (fun u : ℝ => u / H) (Icc 0 (H*s)) (Icc 0 p.T) := by
    intro u hu
    refine ⟨div_nonneg hu.1 hH.le, ?_⟩
    have h1 : u / H ≤ s := by
      rw [div_le_iff₀ hH]
      linarith [hu.2, mul_comm H s]
    exact h1.trans hs.2
  have hx : ContinuousOn (fun u : ℝ => a.x (u/H) i) (Icc 0 (H*s)) :=
    (ha.continuous_x i).comp (continuous_id.div_const H).continuousOn hmaps
  have hy : ContinuousOn (fun u : ℝ => a.x (u/H) j) (Icc 0 (H*s)) :=
    (ha.continuous_x j).comp (continuous_id.div_const H).continuousOn hmaps
  unfold scaledR relR relX
  exact (hx.sub hy).norm

theorem localCountM_continuousOn {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (H s : ℝ) (hH : 0 < H) (hs : s ∈ Icc 0 p.T) (i : Fin n) :
    ContinuousOn (fun u => localCountM a H u i) (Icc 0 (H*s)) := by
  unfold localCountM
  refine contOn_finset_sum_gen _ (fun j u => (1 + scaledR a H u i j) ^ (-3:ℝ)) _ ?_
  intro j
  have hc : ContinuousOn (fun u => 1 + scaledR a H u i j) (Icc 0 (H*s)) :=
    continuousOn_const.add (scaledR_continuousOn p a ha H s hH hs i j)
  exact hc.rpow_const (fun u _ => Or.inl (ne_of_gt (by linarith [scaledR_nonneg a H u i j])))

theorem localCountM_bounds {n : ℕ} (a : StressPaths n) (H τ : ℝ) (i : Fin n) :
    0 ≤ localCountM a H τ i ∧ localCountM a H τ i ≤ n := by
  unfold localCountM
  constructor
  · apply Finset.sum_nonneg
    intro j _
    exact Real.rpow_nonneg (by linarith [scaledR_nonneg a H τ i j]) _
  · calc ∑ j ∈ Finset.univ.filter (fun j => i ≠ j), (1 + scaledR a H τ i j) ^ (-3:ℝ)
        ≤ ∑ j ∈ Finset.univ.filter (fun j => i ≠ j), (1:ℝ) :=
          Finset.sum_le_sum fun j _ => Real.rpow_le_one_of_one_le_of_nonpos
            (by linarith [scaledR_nonneg a H τ i j]) (by norm_num)
      _ = ((Finset.univ.filter (fun j => i ≠ j)).card : ℝ) := by simp
      _ ≤ n := by exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)

theorem prefixLocalM_eq_indicator {n : ℕ} (a : StressPaths n) (H s : ℝ) (i : Fin n) :
    (fun u => prefixLocalM a H s u i) = (Icc 0 (H*s)).indicator (fun u => localCountM a H u i) := by
  funext u
  by_cases hu : u ∈ Icc 0 (H*s)
  · simp [prefixLocalM, indicator_of_mem hu, hu]
  · simp [prefixLocalM, indicator_of_notMem hu, hu]

theorem prefixLocalM_aesm {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s : ℝ) (hH : 0 < H) (hs : s ∈ Icc 0 p.T) (i : Fin n) :
    AEStronglyMeasurable (fun u => prefixLocalM a H s u i) volume := by
  rw [prefixLocalM_eq_indicator]
  exact (aestronglyMeasurable_indicator_iff measurableSet_Icc).2
    ((localCountM_continuousOn p a ha H s hH hs i).aestronglyMeasurable measurableSet_Icc)

theorem prefixLocalM_nonneg {n : ℕ} (a : StressPaths n) (H s u : ℝ) (i : Fin n) :
    0 ≤ prefixLocalM a H s u i := by
  unfold prefixLocalM
  split_ifs
  · exact (localCountM_bounds a H u i).1
  · exact le_rfl

theorem prefixLocalM_le {n : ℕ} (a : StressPaths n) (H s u : ℝ) (i : Fin n) :
    prefixLocalM a H s u i ≤ n := by
  unfold prefixLocalM
  split_ifs
  · exact (localCountM_bounds a H u i).2
  · exact Nat.cast_nonneg _

/-- G1: maximum exists, is 1-Lipschitz, and either a fast or a long excursion.
H is a finite dyadic speed scale, and all budgets use the same prefix. -/
theorem tent_height_facts {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s : ℝ) (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) :
    ∀ i : Fin n, LipschitzWith 1 (fun t => tentHeight p a H s t i) ∧
      ∀ t : ℝ, Real.sqrt (tentEta p/(p.k*ell p H)) ≤ tentHeight p a H s t i ∧
      ell p H*(tentHeight p a H s t i)^2 ≤ tentEta p ∧
      ell p H*(∫ u, tent t (tentHeight p a H s t i) u*prefixLocalM a H s u i) ≤ tentEta p ∧
      (ell p H*(tentHeight p a H s t i)^2=tentEta p ∨
       ell p H*(∫ u, tent t (tentHeight p a H s t i) u*prefixLocalM a H s u i)=tentEta p) := by
  intro i
  have hv := ha.valid
  unfold StressParams.Valid at hv
  obtain ⟨hN2, hk1, -, -, -, -, -, hlam, -⟩ := hv
  obtain ⟨j, -, hH1, -⟩ := hH
  have hHpos : 0 < H := by linarith
  have hN2R : (2:ℝ) ≤ p.N := by exact_mod_cast hN2
  have hk1R : (1:ℝ) ≤ p.k := by exact_mod_cast hk1
  have hMK : ((n:ℕ):ℝ) ≤ p.k := by exact_mod_cast ha.count
  have hL : 0 < ell p H := by
    unfold ell
    exact div_pos hlam (pow_pos hHpos 2)
  have hlog : 0 < logScale p.N := by
    unfold logScale
    apply Real.log_pos
    linarith
  have hE : 0 < tentEta p := by
    unfold tentEta
    exact Real.rpow_pos_of_pos hlog _
  obtain ⟨hlip, hrest⟩ := tentSup_facts (fun u => prefixLocalM a H s u i) (n:ℝ)
    (prefixLocalM_aesm p a ha H s hHpos hs i)
    (fun u => prefixLocalM_nonneg a H s u i)
    (fun u => by
      rw [abs_of_nonneg (prefixLocalM_nonneg a H s u i)]
      exact prefixLocalM_le a H s u i)
    (ell p H) (tentEta p) (p.k:ℝ) hL hE (by linarith) hk1R hMK
  have hk : ∀ t, tentHeight p a H s t i =
      sSup (tentSet (fun u => prefixLocalM a H s u i) (ell p H) (tentEta p) t) :=
    fun t => rfl
  have hfun : (fun t => tentHeight p a H s t i) =
      fun t => sSup (tentSet (fun u => prefixLocalM a H s u i) (ell p H) (tentEta p) t) :=
    funext hk
  refine ⟨?_, fun t => ?_⟩
  · rw [hfun]
    exact LipschitzWith.of_dist_le_mul fun x y => by simpa [Real.dist_eq] using hlip x y
  · rw [hk t]
    exact hrest t

theorem speed_pos {p : StressParams} {H : ℝ} (hH : speedScale p H) : 0 < H := by
  obtain ⟨j, -, hH1, -⟩ := hH
  linarith

theorem ell_pos {n : ℕ} {p : StressParams} {a : StressPaths n} (ha : StressData p a)
    (H : ℝ) (hH : 0 < H) : 0 < ell p H := by
  have hv := ha.valid
  unfold StressParams.Valid at hv
  obtain ⟨hN2, hk1, -, -, -, -, -, hlam, -⟩ := hv
  unfold ell
  exact div_pos hlam (pow_pos hH 2)

theorem tentEta_pos {n : ℕ} {p : StressParams} {a : StressPaths n} (ha : StressData p a) :
    0 < tentEta p := by
  have hv := ha.valid
  unfold StressParams.Valid at hv
  obtain ⟨hN2, -⟩ := hv
  have hN2R : (2:ℝ) ≤ p.N := by exact_mod_cast hN2
  have hlog : 0 < logScale p.N := by
    unfold logScale
    apply Real.log_pos
    linarith
  unfold tentEta
  exact Real.rpow_pos_of_pos hlog _

theorem lof_pow_nonneg {n : ℕ} (a : StressPaths n) (H τ : ℝ) (i j : Fin n) :
    0 ≤ (1 + scaledR a H τ i j) ^ (-3:ℝ) :=
  Real.rpow_nonneg (by linarith [scaledR_nonneg a H τ i j]) _

theorem lof_ite_nonneg (P : Prop) [Decidable P] (x : ℝ) (hx : 0 ≤ x) :
    0 ≤ (if P then x else 0) := by
  split_ifs
  · exact hx
  · exact le_rfl

theorem lof_scaledR_comm {n : ℕ} (a : StressPaths n) (H τ : ℝ) (i j : Fin n) :
    scaledR a H τ j i = scaledR a H τ i j := by
  unfold scaledR relR relX
  rw [norm_sub_rev]

theorem lof_scaledR_tri {n : ℕ} (a : StressPaths n) (H τ : ℝ) (i j l : Fin n) :
    scaledR a H τ i l ≤ scaledR a H τ i j + scaledR a H τ j l := by
  unfold scaledR relR relX
  have h := norm_add_le (a.x (τ/H) i - a.x (τ/H) j) (a.x (τ/H) j - a.x (τ/H) l)
  rw [sub_add_sub_cancel] at h
  exact h

theorem lof_retained {n : ℕ} {a : StressPaths n} {H s rho : ℝ} {i j : Fin n} {e : ℝ × ℝ}
    (hrho : rho ∈ Icc (1/2:ℝ) 1) (he : retainedExcursion a H s rho i j e) :
    0 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ H*s ∧ ∀ u ∈ Icc e.1 e.2, scaledR a H u i j ≤ 1 := by
  obtain ⟨hdeep, -, -⟩ := he
  obtain ⟨he1, hlt, he2, hr1, hr2, hint, -⟩ := hdeep
  refine ⟨he1, hlt, he2, ?_⟩
  intro u hu
  have hr1' : scaledR a H e.1 i j = rho := hr1
  have hr2' : scaledR a H e.2 i j = rho := hr2
  have hrho1 : rho ≤ 1 := hrho.2
  rcases eq_or_lt_of_le hu.1 with h1 | h1
  · rw [← h1, hr1']
    exact hrho1
  rcases eq_or_lt_of_le hu.2 with h2 | h2
  · rw [h2, hr2']
    exact hrho1
  have hlt' : scaledR a H u i j < rho := hint u ⟨h1, h2⟩
  linarith

theorem lof_pow_le {n : ℕ} (a : StressPaths n) (H τ : ℝ) (i j l : Fin n)
    (hr : scaledR a H τ i j ≤ 1) :
    (1 + scaledR a H τ j l) ^ (-3:ℝ) ≤ 8 * (1 + scaledR a H τ i l) ^ (-3:ℝ) := by
  have hA : 0 < 1 + scaledR a H τ j l := by linarith [scaledR_nonneg a H τ j l]
  have hB0 : 0 < 1 + scaledR a H τ i l := by linarith [scaledR_nonneg a H τ i l]
  have hB : 1 + scaledR a H τ i l ≤ 2 * (1 + scaledR a H τ j l) := by
    have := lof_scaledR_tri a H τ i j l
    linarith [scaledR_nonneg a H τ j l]
  have hB3 : (1 + scaledR a H τ i l)^3 ≤ 8 * (1 + scaledR a H τ j l)^3 := by
    calc (1 + scaledR a H τ i l)^3 ≤ (2 * (1 + scaledR a H τ j l))^3 :=
          pow_le_pow_left₀ hB0.le hB 3
      _ = 8 * (1 + scaledR a H τ j l)^3 := by ring
  rw [rpow_neg3_eq _ hA, rpow_neg3_eq _ hB0]
  simp only [inv_eq_one_div]
  rw [mul_one_div, div_le_div_iff₀ (pow_pos hA 3) (pow_pos hB0 3)]
  linarith

theorem lof_lc_le_nine {n : ℕ} (a : StressPaths n) (H τ : ℝ) (i j : Fin n) (hij : i ≠ j)
    (hr : scaledR a H τ i j ≤ 1) :
    localCountM a H τ j ≤ 9 * localCountM a H τ i := by
  unfold localCountM
  simp only [Finset.sum_filter]
  have hpt : ∀ l : Fin n, (if j ≠ l then (1 + scaledR a H τ j l) ^ (-3:ℝ) else 0) ≤
      8 * (if i ≠ l then (1 + scaledR a H τ i l) ^ (-3:ℝ) else 0) +
        (if l = i then (1 + scaledR a H τ i j) ^ (-3:ℝ) else 0) := by
    intro l
    by_cases hlj : j = l
    · rw [if_neg (fun h => h hlj)]
      apply add_nonneg
      · apply mul_nonneg (by norm_num)
        exact lof_ite_nonneg _ _ (lof_pow_nonneg a H τ i l)
      · exact lof_ite_nonneg _ _ (lof_pow_nonneg a H τ i j)
    by_cases hli : l = i
    · rw [hli, if_pos (Ne.symm hij), if_neg (fun h => h rfl), if_pos rfl,
        lof_scaledR_comm, mul_zero, zero_add]
    · rw [if_pos hlj, if_pos (Ne.symm hli), if_neg hli, add_zero]
      exact lof_pow_le a H τ i j l hr
  have key := Finset.sum_le_sum (fun l (_ : l ∈ Finset.univ) => hpt l)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq'] at key
  simp only [Finset.mem_univ, if_true] at key
  have hsing : (1 + scaledR a H τ i j) ^ (-3:ℝ) ≤
      ∑ l, (if i ≠ l then (1 + scaledR a H τ i l) ^ (-3:ℝ) else 0) := by
    have := Finset.single_le_sum (f := fun l => if i ≠ l then (1 + scaledR a H τ i l) ^ (-3:ℝ) else 0)
      (fun l _ => lof_ite_nonneg _ _ (lof_pow_nonneg a H τ i l)) (Finset.mem_univ j)
    simpa [hij] using this
  linarith

theorem lof_tentEta_small (c : ℝ) (hc : 0 < c) (p : StressParams)
    (hN : ⌈Real.exp (1 + 1/c)⌉₊ ≤ p.N) : tentEta p ≤ c := by
  have hpos : 0 < 1 + 1/c := by
    have : 0 < 1/c := by positivity
    linarith
  have hM1 : 1 ≤ 1 + 1/c := by
    have : 0 < 1/c := by positivity
    linarith
  have hexp : Real.exp (1 + 1/c) ≤ (p.N:ℝ) :=
    le_trans (Nat.le_ceil _) (by exact_mod_cast hN)
  have hlog : 1 + 1/c ≤ logScale p.N := by
    unfold logScale
    have h2N : Real.exp (1 + 1/c) ≤ 2 * (p.N:ℝ) := by
      have : (0:ℝ) ≤ (p.N:ℝ) := Nat.cast_nonneg _
      linarith
    calc 1 + 1/c = Real.log (Real.exp (1 + 1/c)) := (Real.log_exp _).symm
      _ ≤ Real.log (2 * (p.N:ℝ)) := Real.log_le_log (Real.exp_pos _) h2N
  unfold tentEta
  calc (logScale p.N) ^ (-8:ℝ) ≤ (1 + 1/c) ^ (-8:ℝ) :=
        Real.rpow_le_rpow_of_nonpos hpos hlog (by norm_num)
    _ ≤ (1 + 1/c) ^ (-1:ℝ) := Real.rpow_le_rpow_of_exponent_le hM1 (by norm_num)
    _ = (1 + 1/c)⁻¹ := Real.rpow_neg_one _
    _ ≤ c := by
      rw [← one_div, div_le_iff₀ hpos]
      have : c * (1 + 1/c) = c + 1 := by field_simp
      linarith

theorem lof_fast {n : ℕ} {p : StressParams} {a : StressPaths n} (ha : StressData p a)
    (H s rho : ℝ) (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (hrho : rho ∈ Icc (1/2:ℝ) 1)
    (i j : Fin n) (hij : i < j) (e : ℝ × ℝ) (he : retainedExcursion a H s rho i j e)
    (hl : ¬ longPassage p a H s i e) :
    ell p H * (e.2 - e.1) * (∫ τ in Icc e.1 e.2, localCountM a H τ i + localCountM a H τ j)
      ≤ 10/99 * tentEta p := by
  have hH0 := speed_pos hH
  have hL0 := ell_pos ha H hH0
  have hE0 := tentEta_pos ha
  obtain ⟨hlip, hfac⟩ := tent_height_facts p a ha H s hH hs i
  obtain ⟨he1, hlt, he2, hrle⟩ := lof_retained hrho he
  have hsub : Icc e.1 e.2 ⊆ Icc 0 (H*s) := Icc_subset_Icc he1 he2
  have hlen0 : 0 < e.2 - e.1 := by linarith
  have hne : ((fun t => tentHeight p a H s t i) '' Icc e.1 e.2).Nonempty :=
    ⟨_, Set.mem_image_of_mem _ (left_mem_Icc.2 hlt.le)⟩
  have hlong : e.2 - e.1 < longTheta * sSup ((fun t => tentHeight p a H s t i) '' Icc e.1 e.2) := by
    unfold longPassage at hl
    push_neg at hl
    exact hl
  have hlt' : longTheta = 1/200 := rfl
  rw [hlt'] at hlong
  have hS200 : 200 * (e.2 - e.1) < sSup ((fun t => tentHeight p a H s t i) '' Icc e.1 e.2) := by
    linarith
  have hSpos : sSup ((fun t => tentHeight p a H s t i) '' Icc e.1 e.2) / 2 <
      sSup ((fun t => tentHeight p a H s t i) '' Icc e.1 e.2) := by
    linarith
  obtain ⟨y, ⟨t, ht, hyt⟩, hy⟩ := exists_lt_of_lt_csSup hne hSpos
  have hh : sSup ((fun t => tentHeight p a H s t i) '' Icc e.1 e.2) / 2 <
      tentHeight p a H s t i := by
    rw [← hyt] at hy
    exact hy
  have htent : ∀ τ ∈ Icc e.1 e.2, 99 * (e.2 - e.1) ≤ tent t (tentHeight p a H s t i) τ := by
    intro τ hτ
    unfold tent
    have habs : |τ - t| ≤ e.2 - e.1 :=
      abs_le.2 ⟨by linarith [hτ.1, ht.2], by linarith [hτ.2, ht.1]⟩
    have : tentHeight p a H s t i - (e.2 - e.1) ≤
        max 0 (tentHeight p a H s t i - |τ - t|) :=
      le_max_of_le_right (by linarith)
    linarith
  have hcont_lc : ContinuousOn (fun τ => localCountM a H τ i) (Icc 0 (H*s)) :=
    localCountM_continuousOn p a ha H s hH0 hs i
  have hcont_lc' : ContinuousOn (fun τ => localCountM a H τ j) (Icc 0 (H*s)) :=
    localCountM_continuousOn p a ha H s hH0 hs j
  have hIi : IntegrableOn (fun τ => localCountM a H τ i) (Icc e.1 e.2) :=
    ((hcont_lc.mono hsub)).integrableOn_compact isCompact_Icc
  have hIj : IntegrableOn (fun τ => localCountM a H τ j) (Icc e.1 e.2) :=
    ((hcont_lc'.mono hsub)).integrableOn_compact isCompact_Icc
  have hsum : ∫ τ in Icc e.1 e.2, (localCountM a H τ i + localCountM a H τ j) ≤
      10 * ∫ τ in Icc e.1 e.2, localCountM a H τ i := by
    rw [← integral_const_mul]
    apply setIntegral_mono_on (hIi.add hIj) (hIi.const_mul 10) measurableSet_Icc
    intro τ hτ
    have h9 := lof_lc_le_nine a H τ i j hij.ne (hrle τ hτ)
    have h0 : 0 ≤ localCountM a H τ i := (localCountM_bounds a H τ i).1
    show localCountM a H τ i + localCountM a H τ j ≤ 10 * localCountM a H τ i
    linarith
  have h0t : 0 ≤ tentHeight p a H s t i := le_trans (Real.sqrt_nonneg _) (hfac t).1
  have hJ_le : ∫ τ in Icc e.1 e.2, tent t (tentHeight p a H s t i) τ * prefixLocalM a H s τ i ≤
      ∫ τ, tent t (tentHeight p a H s t i) τ * prefixLocalM a H s τ i :=
    setIntegral_le_integral
      (tentK_int (fun u => prefixLocalM a H s u i) n (prefixLocalM_aesm p a ha H s hH0 hs i)
        (fun u => by
          rw [abs_of_nonneg (prefixLocalM_nonneg a H s u i)]
          exact prefixLocalM_le a H s u i) t _ _ h0t le_rfl)
      (ae_of_all _ fun u => mul_nonneg (le_max_left _ _) (prefixLocalM_nonneg a H s u i))
  have hcongr : ∫ τ in Icc e.1 e.2, tent t (tentHeight p a H s t i) τ * localCountM a H τ i =
      ∫ τ in Icc e.1 e.2, tent t (tentHeight p a H s t i) τ * prefixLocalM a H s τ i := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro τ hτ
    simp only [prefixLocalM, if_pos (hsub hτ)]
  have htc : Continuous (fun τ => tent t (tentHeight p a H s t i) τ) := by
    unfold tent
    fun_prop
  have hIT : IntegrableOn (fun τ => tent t (tentHeight p a H s t i) τ * localCountM a H τ i)
      (Icc e.1 e.2) :=
    ((htc.continuousOn.mul (hcont_lc.mono hsub))).integrableOn_compact isCompact_Icc
  have hBJ : 99 * (e.2 - e.1) * ∫ τ in Icc e.1 e.2, localCountM a H τ i ≤
      ∫ τ in Icc e.1 e.2, tent t (tentHeight p a H s t i) τ * localCountM a H τ i := by
    rw [← integral_const_mul]
    apply setIntegral_mono_on (hIi.const_mul _) hIT measurableSet_Icc
    intro τ hτ
    exact mul_le_mul_of_nonneg_right (htent τ hτ) (localCountM_bounds a H τ i).1
  have hJE : ell p H * ∫ τ, tent t (tentHeight p a H s t i) τ * prefixLocalM a H s τ i ≤
      tentEta p := (hfac t).2.2.1
  have key : ell p H * (99 * (e.2 - e.1) * ∫ τ in Icc e.1 e.2, localCountM a H τ i) ≤
      tentEta p := by
    have hX : 99 * (e.2 - e.1) * ∫ τ in Icc e.1 e.2, localCountM a H τ i ≤
        ∫ τ, tent t (tentHeight p a H s t i) τ * prefixLocalM a H s τ i := by
      rw [← hcongr] at hJ_le
      linarith
    exact le_trans (mul_le_mul_of_nonneg_left hX hL0.le) hJE
  calc ell p H * (e.2 - e.1) * (∫ τ in Icc e.1 e.2, localCountM a H τ i + localCountM a H τ j)
      ≤ ell p H * (e.2 - e.1) * (10 * ∫ τ in Icc e.1 e.2, localCountM a H τ i) :=
        mul_le_mul_of_nonneg_left hsum (mul_nonneg hL0.le hlen0.le)
    _ = 10/99 * (ell p H * (99 * (e.2 - e.1) * ∫ τ in Icc e.1 e.2, localCountM a H τ i)) := by
        ring
    _ ≤ 10/99 * tentEta p := mul_le_mul_of_nonneg_left key (by norm_num)


/-- G1: long complement obeys the fast duration test for any fixed c>0, eventually. -/
theorem long_or_fast (c : ℝ) (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
      N₀ ≤ p.N → ∀ H s rho, speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 →
      ∀ (i j : Fin n) (e : ℝ × ℝ), i < j → retainedExcursion a H s rho i j e →
        fastPassage p a H c i j e ∨ longPassage p a H s i e := by
  refine ⟨⌈Real.exp (1 + 1/c)⌉₊, ?_⟩
  intro n p a ha hN H s rho hH hs hrho i j e hij he
  by_cases hl : longPassage p a H s i e
  · exact Or.inr hl
  · left
    have h1 := lof_fast ha H s rho hH hs hrho i j hij e he hl
    have h2 := lof_tentEta_small c hc p hN
    unfold fastPassage
    linarith


noncomputable def observationBase (n : ℕ) : Measure (ℝ × Fin n) :=
  volume.prod Measure.count

noncomputable def observationDensity {n : ℕ} (p : StressParams) (a : StressPaths n)
    (H s t : ℝ) (i : Fin n) (z : ℝ × Fin n) : ℝ :=
  if z.1 ∈ Icc 0 (H*s) ∧ z.2 ≠ i then
    ell p H/(tentEta p)*tent t (tentHeight p a H s t i) z.1*
      (1+scaledR a H z.1 i z.2)^(-3:ℝ) else 0

noncomputable def observations {n : ℕ} (p : StressParams) (a : StressPaths n)
    (H s t : ℝ) (i : Fin n) : Measure (ℝ × Fin n) :=
  (observationBase n).withDensity (fun z => ENNReal.ofReal (observationDensity p a H s t i z))

noncomputable def heightIndex (h : ℝ) : ℤ := Int.floor (Real.log h/Real.log 2)
noncomputable def heightUnit (j : ℤ) : ℝ := (2:ℝ)^j
noncomputable def cellLength (U : ℝ) : ℝ := longTheta*U/64

noncomputable def longCellIndex (U t : ℝ) : ℤ := Int.floor (t/cellLength U)
noncomputable def longCellMid (U : ℝ) (c : ℤ) : ℝ := ((c:ℝ)+1/2)*cellLength U

noncomputable def longCellExtended (U : ℝ) (c : ℤ) : Set ℝ :=
  Icc ((c:ℝ)*cellLength U-3*U) (((c:ℝ)+1)*cellLength U+3*U)

noncomputable def fastObsM {n : ℕ} (a : StressPaths n) (H τ : ℝ) (i : Fin n) : ℝ :=
  ∑ l ∈ Finset.univ.filter (fun l => l ≠ i ∧ 1 < ‖scaledW a H τ i l‖),
    (1+scaledR a H τ i l)^(-3:ℝ)

def cleanLong {n : ℕ} (p : StressParams) (a : StressPaths n) (H s : ℝ)
    (i j : Fin n) (e : ℝ × ℝ) : Prop :=
  (∫ u in Icc e.1 e.2, ‖scaledAccel p a H u i‖+‖scaledAccel p a H u j‖) ≤ 1 ∧
  ∀ t ∈ Icc e.1 e.2,
    let U := heightUnit (heightIndex (tentHeight p a H s t i))
    let E := longCellExtended U (longCellIndex U t)
    E ⊆ Icc 0 (H*s) ∧
    (∫ u in E, ‖a.f (u/H) i‖/H^2) ≤ negativeLimit p ∧
    2*ell p H*U/tentEta p*(∫ u in E, fastObsM a H u i) ≤ obsKappa

theorem observationDensity_nonneg {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s t : ℝ) (i : Fin n) (hH : 0 < H) (z : ℝ × Fin n) :
    0 ≤ observationDensity p a H s t i z := by
  unfold observationDensity
  split_ifs
  · exact mul_nonneg (mul_nonneg (div_nonneg (ell_pos ha H hH).le (tentEta_pos ha).le)
      (le_max_left _ _)) (Real.rpow_nonneg (by linarith [scaledR_nonneg a H z.1 i z.2]) _)
  · exact le_rfl

theorem observationDensity_section_measurable {n : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (H s t : ℝ) (hH : 0 < H) (hs : s ∈ Icc 0 p.T) (i k : Fin n) :
    Measurable (fun u => observationDensity p a H s t i (u, k)) := by
  by_cases hki : k = i
  · have hfun : (fun u => observationDensity p a H s t i (u, k)) = fun _ => 0 := by
      funext u
      simp [observationDensity, hki]
    rw [hfun]
    exact measurable_const
  · have htc : Continuous (fun u => tent t (tentHeight p a H s t i) u) := by
      unfold tent
      fun_prop
    have hcont : ContinuousOn (fun u => ell p H / tentEta p * tent t (tentHeight p a H s t i) u *
        (1 + scaledR a H u i k) ^ (-3:ℝ)) (Icc 0 (H*s)) :=
      ((continuous_const.mul htc).continuousOn.mul
        (have hc1 : ContinuousOn (fun u => 1 + scaledR a H u i k) (Icc 0 (H*s)) :=
          continuousOn_const.add (scaledR_continuousOn p a ha H s hH hs i k)
         hc1.rpow_const (fun u _ => Or.inl (ne_of_gt (by
          linarith [scaledR_nonneg a H u i k])))))
    have hfun : (fun u => observationDensity p a H s t i (u, k)) =
        (Icc 0 (H*s)).piecewise (fun u => ell p H / tentEta p * tent t (tentHeight p a H s t i) u *
          (1 + scaledR a H u i k) ^ (-3:ℝ)) (fun _ => 0) := by
      funext u
      by_cases hu : u ∈ Icc 0 (H*s)
      · simp [observationDensity, Set.piecewise, hu, hki]
      · simp [observationDensity, Set.piecewise, hu]
    rw [hfun]
    exact hcont.measurable_piecewise continuousOn_const measurableSet_Icc

theorem dens_sum_eq {n : ℕ} (p : StressParams) (a : StressPaths n)
    (H s t : ℝ) (i : Fin n) (x : ℝ) :
    ∑ k, observationDensity p a H s t i (x, k) =
      ell p H / tentEta p * (tent t (tentHeight p a H s t i) x * prefixLocalM a H s x i) := by
  by_cases hx : x ∈ Icc 0 (H*s)
  · have hfil : Finset.univ.filter (fun k => k ≠ i) = Finset.univ.filter (fun k => i ≠ k) :=
      Finset.filter_congr (fun k _ => ne_comm)
    simp only [observationDensity, hx, true_and, prefixLocalM, if_true]
    unfold localCountM
    rw [← Finset.sum_filter, hfil, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  · simp [observationDensity, prefixLocalM, hx]

theorem observations_univ_eq {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s : ℝ) (hH : 0 < H) (hs : s ∈ Icc 0 p.T) (t : ℝ) (i : Fin n)
    (h0 : 0 ≤ tentHeight p a H s t i) :
    observations p a H s t i univ = ENNReal.ofReal (ell p H / tentEta p *
      ∫ u, tent t (tentHeight p a H s t i) u * prefixLocalM a H s u i) := by
  have hmeas : Measurable (fun z => ENNReal.ofReal (observationDensity p a H s t i z)) := by
    apply Measurable.ennreal_ofReal
    apply measurable_from_prod_countable_left
    intro k
    exact observationDensity_section_measurable p a ha H s t hH hs i k
  have hint : Integrable (fun u => ell p H / tentEta p *
      (tent t (tentHeight p a H s t i) u * prefixLocalM a H s u i)) :=
    (tentK_int (fun u => prefixLocalM a H s u i) n (prefixLocalM_aesm p a ha H s hH hs i)
      (fun u => by
        rw [abs_of_nonneg (prefixLocalM_nonneg a H s u i)]
        exact prefixLocalM_le a H s u i) t _ _ h0 le_rfl).const_mul _
  have hmass : observations p a H s t i univ =
      ∫⁻ z, ENNReal.ofReal (observationDensity p a H s t i z) ∂(volume.prod Measure.count) := by
    unfold observations observationBase
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [hmass, lintegral_prod _ hmeas.aemeasurable]
  simp only [lintegral_count, tsum_fintype]
  have hpt : ∀ x : ℝ, ∑ k, ENNReal.ofReal (observationDensity p a H s t i (x, k)) =
      ENNReal.ofReal (ell p H / tentEta p *
        (tent t (tentHeight p a H s t i) x * prefixLocalM a H s x i)) := by
    intro x
    rw [← dens_sum_eq p a H s t i x]
    exact (ENNReal.ofReal_sum_of_nonneg
      (fun k _ => observationDensity_nonneg p a ha H s t i hH (x, k))).symm
  simp only [hpt]
  rw [← ofReal_integral_eq_lintegral_ofReal hint]
  · rw [integral_const_mul]
  · exact ae_of_all _ fun x => mul_nonneg (div_nonneg (ell_pos ha H hH).le
      (tentEta_pos ha).le) (mul_nonneg (le_max_left _ _) (prefixLocalM_nonneg a H s x i))

theorem tent_integral_lower {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s rho : ℝ) (hH : 0 < H) (hs : s ∈ Icc 0 p.T) (hrho : rho ∈ Icc (1/2:ℝ) 1)
    (i j : Fin n) (hij : i < j) (e : ℝ × ℝ) (he : retainedExcursion a H s rho i j e)
    (hl : longPassage p a H s i e) (t : ℝ) (ht : t ∈ Icc e.1 e.2)
    (hlip : LipschitzWith 1 (fun t => tentHeight p a H s t i))
    (h0 : 0 ≤ tentHeight p a H s t i) :
    (tentHeight p a H s t i)^2/3200 ≤
      ∫ u, tent t (tentHeight p a H s t i) u * prefixLocalM a H s u i := by
  obtain ⟨hdeep, -, -⟩ := he
  obtain ⟨he1, -, he2, hr1, hr2, hint, -⟩ := hdeep
  have hrle : ∀ u ∈ Icc e.1 e.2, scaledR a H u i j ≤ 1 := by
    intro u hu
    have hr1' : scaledR a H e.1 i j = rho := hr1
    have hr2' : scaledR a H e.2 i j = rho := hr2
    have hrho1 : rho ≤ 1 := hrho.2
    rcases eq_or_lt_of_le hu.1 with h1 | h1
    · rw [← h1, hr1']
      exact hrho1
    rcases eq_or_lt_of_le hu.2 with h2 | h2
    · rw [h2, hr2']
      exact hrho1
    have hlt : scaledR a H u i j < rho := hint u ⟨h1, h2⟩
    linarith
  have hsub : Icc e.1 e.2 ⊆ Icc 0 (H*s) := Icc_subset_Icc he1 he2
  have hF1 : ∀ u ∈ Icc e.1 e.2, 1/8 ≤ prefixLocalM a H s u i := by
    intro u hu
    have hu' := hsub hu
    unfold prefixLocalM
    rw [if_pos hu']
    unfold localCountM
    have hj : j ∈ Finset.univ.filter (fun k => i ≠ k) := Finset.mem_filter.2 ⟨Finset.mem_univ _, hij.ne⟩
    have hsingle := Finset.single_le_sum (f := fun k => (1 + scaledR a H u i k) ^ (-3:ℝ))
        (fun k _ => Real.rpow_nonneg (by linarith [scaledR_nonneg a H u i k]) _) hj
    have h2 : (2:ℝ) ^ (-3:ℝ) ≤ (1 + scaledR a H u i j) ^ (-3:ℝ) :=
      Real.rpow_le_rpow_of_nonpos (by linarith [scaledR_nonneg a H u i j])
        (by linarith [hrle u hu]) (by norm_num)
    have h3 : (2:ℝ) ^ (-3:ℝ) = 1/8 := by
      rw [Real.rpow_neg (by norm_num)]
      norm_num
    calc (1/8:ℝ) = (2:ℝ) ^ (-3:ℝ) := h3.symm
      _ ≤ (1 + scaledR a H u i j) ^ (-3:ℝ) := h2
      _ ≤ _ := hsingle
  have hlen : tentHeight p a H s t i / 200 ≤ e.2 - e.1 := by
    have hbdd : BddAbove ((fun t => tentHeight p a H s t i) '' Icc e.1 e.2) :=
      isCompact_Icc.bddAbove_image hlip.continuous.continuousOn
    have hsup : tentHeight p a H s t i ≤ sSup ((fun t => tentHeight p a H s t i) '' Icc e.1 e.2) :=
      le_csSup hbdd (Set.mem_image_of_mem _ ht)
    have hlt : longTheta = 1/200 := rfl
    have hmul : longTheta * tentHeight p a H s t i ≤
        longTheta * sSup ((fun t => tentHeight p a H s t i) '' Icc e.1 e.2) :=
      mul_le_mul_of_nonneg_left hsup (by rw [hlt]; norm_num)
    have hl' : e.2 - e.1 ≥ longTheta * sSup ((fun t => tentHeight p a H s t i) '' Icc e.1 e.2) := hl
    rw [hlt] at hmul hl'
    linarith
  have hJlen : tentHeight p a H s t i / 200 ≤
      min e.2 (t + tentHeight p a H s t i / 2) - max e.1 (t - tentHeight p a H s t i / 2) := by
    rw [min_def, max_def]
    split_ifs <;> linarith [ht.1, ht.2]
  have hJsub : Icc (max e.1 (t - tentHeight p a H s t i / 2))
      (min e.2 (t + tentHeight p a H s t i / 2)) ⊆ Icc e.1 e.2 :=
    Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have hpt : ∀ u ∈ Icc (max e.1 (t - tentHeight p a H s t i / 2))
      (min e.2 (t + tentHeight p a H s t i / 2)),
      tentHeight p a H s t i / 16 ≤ tent t (tentHeight p a H s t i) u * prefixLocalM a H s u i := by
    intro u hu
    have hu1 : e.1 ≤ u := le_trans (le_max_left _ _) hu.1
    have hu2 : u ≤ e.2 := le_trans hu.2 (min_le_left _ _)
    have hu3 : t - tentHeight p a H s t i / 2 ≤ u := le_trans (le_max_right _ _) hu.1
    have hu4 : u ≤ t + tentHeight p a H s t i / 2 := le_trans hu.2 (min_le_right _ _)
    have habs : |u - t| ≤ tentHeight p a H s t i / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    have htent : tentHeight p a H s t i / 2 ≤ tent t (tentHeight p a H s t i) u := by
      unfold tent
      exact le_max_of_le_right (by linarith)
    have hF := hF1 u ⟨hu1, hu2⟩
    have hhalf : 0 ≤ tentHeight p a H s t i / 2 := by linarith
    calc tentHeight p a H s t i / 16 = (tentHeight p a H s t i / 2) * (1/8) := by ring
      _ ≤ tent t (tentHeight p a H s t i) u * prefixLocalM a H s u i :=
        mul_le_mul htent hF (by norm_num) (le_trans hhalf htent)
  have hint_g : Integrable (fun u => tent t (tentHeight p a H s t i) u * prefixLocalM a H s u i) :=
    tentK_int (fun u => prefixLocalM a H s u i) n (prefixLocalM_aesm p a ha H s hH hs i)
      (fun u => by
        rw [abs_of_nonneg (prefixLocalM_nonneg a H s u i)]
        exact prefixLocalM_le a H s u i) t _ _ h0 le_rfl
  have hvol : volume.real (Icc (max e.1 (t - tentHeight p a H s t i / 2))
      (min e.2 (t + tentHeight p a H s t i / 2))) =
      min e.2 (t + tentHeight p a H s t i / 2) - max e.1 (t - tentHeight p a H s t i / 2) := by
    rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]
  calc (tentHeight p a H s t i)^2/3200
      = (tentHeight p a H s t i / 16) * (tentHeight p a H s t i / 200) := by ring
    _ ≤ (tentHeight p a H s t i / 16) * (min e.2 (t + tentHeight p a H s t i / 2) -
          max e.1 (t - tentHeight p a H s t i / 2)) :=
        mul_le_mul_of_nonneg_left hJlen (by linarith)
    _ = ∫ u in Icc (max e.1 (t - tentHeight p a H s t i / 2))
          (min e.2 (t + tentHeight p a H s t i / 2)), tentHeight p a H s t i / 16 := by
        rw [setIntegral_const, hvol, smul_eq_mul, mul_comm]
    _ ≤ ∫ u in Icc (max e.1 (t - tentHeight p a H s t i / 2))
          (min e.2 (t + tentHeight p a H s t i / 2)),
          tent t (tentHeight p a H s t i) u * prefixLocalM a H s u i :=
        setIntegral_mono_on (integrableOn_const measure_Icc_lt_top.ne)
          hint_g.integrableOn measurableSet_Icc hpt
    _ ≤ ∫ u, tent t (tentHeight p a H s t i) u * prefixLocalM a H s u i :=
        setIntegral_le_integral hint_g (ae_of_all _ fun u =>
          mul_nonneg (le_max_left _ _) (prefixLocalM_nonneg a H s u i))

/-- G3: observation mass and incidence count at a fixed scale/cell. -/
theorem observation_mass {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s rho : ℝ) (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (hrho : rho ∈ Icc (1/2:ℝ) 1)
    (i j : Fin n) (e : ℝ × ℝ) (hij : i < j) (he : retainedExcursion a H s rho i j e)
    (hl : longPassage p a H s i e) (t : ℝ) (ht : t ∈ Icc e.1 e.2) :
    ENNReal.ofReal (8*obsKappa) ≤ observations p a H s t i univ ∧
      observations p a H s t i univ ≤ 1 := by
  have hH0 : 0 < H := speed_pos hH
  have hE0 := tentEta_pos ha
  have hL0 := ell_pos ha H hH0
  obtain ⟨hlip, hfac⟩ := tent_height_facts p a ha H s hH hs i
  obtain ⟨hsq, -, hI1, hdich⟩ := hfac t
  have h0 : 0 ≤ tentHeight p a H s t i := le_trans (Real.sqrt_nonneg _) hsq
  rw [observations_univ_eq p a ha H s hH0 hs t i h0]
  constructor
  · apply ENNReal.ofReal_le_ofReal
    rcases hdich with hc1 | hc2
    · have hcI := tent_integral_lower p a ha H s rho hH0 hs hrho i j hij e he hl t ht hlip h0
      have key : ell p H / tentEta p * ((tentHeight p a H s t i)^2/3200) = 1/3200 := by
        rw [show ell p H / tentEta p * ((tentHeight p a H s t i)^2/3200) =
          (ell p H * (tentHeight p a H s t i)^2) / tentEta p / 3200 by ring, hc1,
          div_self hE0.ne']
      have hmono := mul_le_mul_of_nonneg_left hcI (div_nonneg hL0.le hE0.le)
      calc 8 * obsKappa ≤ 1/3200 := by norm_num [obsKappa, longTheta]
        _ = ell p H / tentEta p * ((tentHeight p a H s t i)^2/3200) := key.symm
        _ ≤ _ := hmono
    · have hone : ell p H / tentEta p *
          ∫ u, tent t (tentHeight p a H s t i) u * prefixLocalM a H s u i = 1 := by
        rw [div_mul_eq_mul_div, hc2, div_self hE0.ne']
      rw [hone]
      norm_num [obsKappa, longTheta]
  · apply ENNReal.ofReal_le_one.2
    rw [div_mul_eq_mul_div, div_le_one hE0]
    exact hI1

theorem inc_deep_disjoint {r : ℝ → ℝ} {T ρ : ℝ} {e e' : ℝ × ℝ}
    (he : DeepExcursion r T ρ e) (he' : DeepExcursion r T ρ e') (hne : e ≠ e') :
    Disjoint (Ioo e.1 e.2) (Ioo e'.1 e'.2) := by
  obtain ⟨-, -, -, a4, a5, a6, -⟩ := he
  obtain ⟨-, -, -, b4, b5, b6, -⟩ := he'
  rw [Set.disjoint_left]
  intro x hx hx'
  have n1 : e'.1 ∉ Ioo e.1 e.2 := fun h => by
    have := a6 _ h
    linarith
  have n2 : e'.2 ∉ Ioo e.1 e.2 := fun h => by
    have := a6 _ h
    linarith
  have n3 : e.1 ∉ Ioo e'.1 e'.2 := fun h => by
    have := b6 _ h
    linarith
  have n4 : e.2 ∉ Ioo e'.1 e'.2 := fun h => by
    have := b6 _ h
    linarith
  have h1 : e.1 ≤ e'.1 := by
    by_contra hc
    push_neg at hc
    exact n3 ⟨hc, by linarith [hx.1, hx'.2]⟩
  have h2 : e'.1 ≤ e.1 := by
    by_contra hc
    push_neg at hc
    exact n1 ⟨hc, by linarith [hx.2, hx'.1]⟩
  have h3 : e'.2 ≤ e.2 := by
    by_contra hc
    push_neg at hc
    exact n4 ⟨by linarith [hx.2, hx'.1], hc⟩
  have h4 : e.2 ≤ e'.2 := by
    by_contra hc
    push_neg at hc
    exact n2 ⟨by linarith [hx.1, hx'.2], hc⟩
  exact hne (Prod.ext (le_antisymm h1 h2) (le_antisymm h4 h3))

theorem inc_sum_indicator_le_one {β : Type*} (F : Finset β) (S : β → Set ℝ)
    (hS : ∀ b ∈ F, ∀ b' ∈ F, b ≠ b' → Disjoint (S b) (S b')) (τ : ℝ) :
    ∑ b ∈ F, (S b).indicator (fun _ => (1:ℝ)) τ ≤ 1 := by
  by_cases h : ∃ b ∈ F, τ ∈ S b
  · obtain ⟨b0, hb0, hτ⟩ := h
    rw [Finset.sum_eq_single b0]
    · rw [indicator_of_mem hτ]
    · intro b hb hne
      rw [indicator_of_notMem]
      intro hτb
      exact Set.disjoint_left.1 (hS b hb b0 hb0 hne) hτb hτ
    · intro h'
      exact absurd hb0 h'
  · push_neg at h
    rw [Finset.sum_eq_zero]
    · norm_num
    · intro b hb
      exact indicator_of_notMem (h b hb) _

theorem inc_geom_len_lower {a b t r : ℝ} (hat : a ≤ t) (htb : t ≤ b) (hr : 0 ≤ r) :
    min (b - a) r ≤ min b (t + r) - max a (t - r) := by
  simp only [min_def, max_def]
  split_ifs <;> linarith

theorem inc_cell_close (U t : ℝ) (hU : 0 < U) (c : ℤ) (hc : longCellIndex U t = c) :
    |t - longCellMid U c| ≤ cellLength U / 2 := by
  have hL : 0 < cellLength U := by
    unfold cellLength longTheta
    positivity
  unfold longCellIndex at hc
  have h1 := Int.floor_le (t / cellLength U)
  have h2 := Int.lt_floor_add_one (t / cellLength U)
  rw [hc] at h1 h2
  rw [le_div_iff₀ hL] at h1
  rw [div_lt_iff₀ hL] at h2
  unfold longCellMid
  rw [abs_le]
  constructor <;> linarith

theorem inc_height_ge_unit {h : ℝ} (hh : 0 < h) {j : ℤ} (hj : heightIndex h = j) :
    heightUnit j ≤ h := by
  unfold heightIndex at hj
  have h1 := Int.floor_le (Real.log h / Real.log 2)
  rw [hj] at h1
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  rw [le_div_iff₀ hl2] at h1
  unfold heightUnit
  apply (Real.log_le_log_iff (zpow_pos two_pos j) hh).1
  rw [Real.log_zpow]
  exact h1

theorem inc_pow_ge_eighth {n : ℕ} (a : StressPaths n) (H τ : ℝ) (i j : Fin n)
    (hr : scaledR a H τ i j ≤ 1) : (1/8:ℝ) ≤ (1 + scaledR a H τ i j) ^ (-3:ℝ) := by
  have h2 : (2:ℝ) ^ (-3:ℝ) ≤ (1 + scaledR a H τ i j) ^ (-3:ℝ) :=
    Real.rpow_le_rpow_of_nonpos (by linarith [scaledR_nonneg a H τ i j]) (by linarith) (by norm_num)
  have h3 : (2:ℝ) ^ (-3:ℝ) = 1/8 := by
    rw [Real.rpow_neg (by norm_num)]
    norm_num
  rw [h3] at h2
  exact h2

theorem inc_longPassage_len {n : ℕ} {p : StressParams} {a : StressPaths n} {H s : ℝ} {i : Fin n}
    {e : ℝ × ℝ} (hlip : LipschitzWith 1 (fun t => tentHeight p a H s t i))
    (hl : longPassage p a H s i e) (t : ℝ) (ht : t ∈ Icc e.1 e.2) :
    tentHeight p a H s t i / 200 ≤ e.2 - e.1 := by
  have hbdd : BddAbove ((fun t => tentHeight p a H s t i) '' Icc e.1 e.2) :=
    isCompact_Icc.bddAbove_image hlip.continuous.continuousOn
  have hsup : tentHeight p a H s t i ≤ sSup ((fun t => tentHeight p a H s t i) '' Icc e.1 e.2) :=
    le_csSup hbdd (Set.mem_image_of_mem _ ht)
  have hlt : longTheta = 1/200 := rfl
  have hmul : longTheta * tentHeight p a H s t i ≤
      longTheta * sSup ((fun t => tentHeight p a H s t i) '' Icc e.1 e.2) :=
    mul_le_mul_of_nonneg_left hsup (by rw [hlt]; norm_num)
  have hl' : e.2 - e.1 ≥ longTheta * sSup ((fun t => tentHeight p a H s t i) '' Icc e.1 e.2) := hl
  rw [hlt] at hmul hl'
  linarith

/-- weight of partner j in the window; zero outside the Icc window. -/
noncomputable def incG {n : ℕ} (a : StressPaths n) (H s t h : ℝ) (i j : Fin n) (τ : ℝ) : ℝ :=
  (Icc 0 (H*s)).indicator (fun τ => tent t h τ * (1 + scaledR a H τ i j) ^ (-3:ℝ)) τ

theorem incG_nonneg {n : ℕ} (a : StressPaths n) (H s t h : ℝ) (i j : Fin n) (τ : ℝ) :
    0 ≤ incG a H s t h i j τ := by
  unfold incG
  by_cases hτ : τ ∈ Icc 0 (H*s)
  · rw [indicator_of_mem hτ]
    exact mul_nonneg (le_max_left _ _) (Real.rpow_nonneg (by linarith [scaledR_nonneg a H τ i j]) _)
  · rw [indicator_of_notMem hτ]

theorem incG_le {n : ℕ} (a : StressPaths n) (H s t h : ℝ) (i j : Fin n) (hij : i ≠ j) (τ : ℝ) :
    incG a H s t h i j τ ≤ tent t h τ * prefixLocalM a H s τ i := by
  unfold incG
  by_cases hτ : τ ∈ Icc 0 (H*s)
  · rw [indicator_of_mem hτ]
    apply mul_le_mul_of_nonneg_left _ (le_max_left _ _)
    unfold prefixLocalM
    rw [if_pos hτ]
    unfold localCountM
    have hj : j ∈ Finset.univ.filter (fun k => i ≠ k) :=
      Finset.mem_filter.2 ⟨Finset.mem_univ _, hij⟩
    exact Finset.single_le_sum (f := fun k => (1 + scaledR a H τ i k) ^ (-3:ℝ))
      (fun k _ => Real.rpow_nonneg (by linarith [scaledR_nonneg a H τ i k]) _) hj
  · rw [indicator_of_notMem hτ]
    unfold prefixLocalM
    rw [if_neg hτ, mul_zero]

theorem incG_integrable {n : ℕ} {p : StressParams} {a : StressPaths n} (ha : StressData p a)
    (H s t h : ℝ) (hH : 0 < H) (hs : s ∈ Icc 0 p.T) (i j : Fin n) (hij : i ≠ j) (h0 : 0 ≤ h) :
    Integrable (incG a H s t h i j) := by
  have htc : Continuous (fun τ => tent t h τ) := by
    unfold tent
    fun_prop
  have hmeas : AEStronglyMeasurable (incG a H s t h i j) volume := by
    have hc1 : ContinuousOn (fun τ => 1 + scaledR a H τ i j) (Icc 0 (H*s)) :=
      continuousOn_const.add (scaledR_continuousOn p a ha H s hH hs i j)
    have hc : ContinuousOn (fun τ => tent t h τ * (1 + scaledR a H τ i j) ^ (-3:ℝ))
        (Icc 0 (H*s)) :=
      (htc.continuousOn.mul (hc1.rpow_const (fun u _ => Or.inl (ne_of_gt (by
        linarith [scaledR_nonneg a H u i j])))))
    unfold incG
    exact (aestronglyMeasurable_indicator_iff measurableSet_Icc).2
      (hc.aestronglyMeasurable measurableSet_Icc)
  refine Integrable.mono' (tentK_int (fun u => prefixLocalM a H s u i) n
    (prefixLocalM_aesm p a ha H s hH hs i)
    (fun u => by
      rw [abs_of_nonneg (prefixLocalM_nonneg a H s u i)]
      exact prefixLocalM_le a H s u i) t h h h0 le_rfl) hmeas (ae_of_all _ fun τ => ?_)
  rw [Real.norm_of_nonneg (incG_nonneg a H s t h i j τ)]
  exact incG_le a H s t h i j hij τ

theorem inc_edge_integral_lower {n : ℕ} {p : StressParams} {a : StressPaths n}
    (ha : StressData p a) (H s rho : ℝ) (hH0 : 0 < H) (hs : s ∈ Icc 0 p.T)
    (hrho : rho ∈ Icc (1/2:ℝ) 1) (i j : Fin n) (hij : i < j) (e : ℝ × ℝ)
    (he : retainedExcursion a H s rho i j e) (te t0 h0 U : ℝ) (hU : 0 < U)
    (hte : te ∈ Icc e.1 e.2) (hte0 : |te - t0| ≤ h0/4) (hh0 : U/2 ≤ h0)
    (hlen : U/200 ≤ e.2 - e.1) :
    U^2/6400 ≤ ∫ τ in Ioo e.1 e.2, incG a H s t0 h0 i j τ := by
  obtain ⟨he1, hlt, he2, hrle⟩ := lof_retained hrho he
  have hsub : Icc e.1 e.2 ⊆ Icc 0 (H*s) := Icc_subset_Icc he1 he2
  have hJsub : Ioo (max e.1 (te - h0/4)) (min e.2 (te + h0/4)) ⊆ Ioo e.1 e.2 :=
    Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _)
  have hJlen : U/200 ≤ min e.2 (te + h0/4) - max e.1 (te - h0/4) := by
    have h1 := inc_geom_len_lower hte.1 hte.2 (by linarith : (0:ℝ) ≤ h0/4)
    have h2 : U/200 ≤ min (e.2 - e.1) (h0/4) := le_min hlen (by linarith)
    linarith
  obtain ⟨hb1, hb2⟩ := abs_le.1 hte0
  have hpt : ∀ τ ∈ Ioo (max e.1 (te - h0/4)) (min e.2 (te + h0/4)),
      U/32 ≤ incG a H s t0 h0 i j τ := by
    intro τ hτ
    have hτe : τ ∈ Ioo e.1 e.2 := hJsub hτ
    have hτI : τ ∈ Icc e.1 e.2 := Ioo_subset_Icc_self hτe
    have hd1 : te - h0/4 < τ := lt_of_le_of_lt (le_max_right _ _) hτ.1
    have hd2 : τ < te + h0/4 := lt_of_lt_of_le hτ.2 (min_le_right _ _)
    have habs : |τ - t0| ≤ h0/2 := abs_le.2 ⟨by linarith, by linarith⟩
    have htent : h0/2 ≤ tent t0 h0 τ := by
      unfold tent
      exact le_max_of_le_right (by linarith [abs_le.1 habs])
    have hpow := inc_pow_ge_eighth a H τ i j (hrle τ hτI)
    unfold incG
    rw [indicator_of_mem (hsub hτI)]
    have h0h : (0:ℝ) ≤ h0/2 := by linarith
    calc U/32 ≤ (h0/2) * (1/8) := by linarith
      _ ≤ tent t0 h0 τ * (1 + scaledR a H τ i j) ^ (-3:ℝ) :=
        mul_le_mul htent hpow (by norm_num) (h0h.trans htent)
  have hIntG : IntegrableOn (incG a H s t0 h0 i j) (Ioo e.1 e.2) :=
    (incG_integrable ha H s t0 h0 hH0 hs i j (ne_of_lt hij) (by linarith)).integrableOn
  have hmono1 : ∫ τ in Ioo (max e.1 (te - h0/4)) (min e.2 (te + h0/4)), incG a H s t0 h0 i j τ ≤
      ∫ τ in Ioo e.1 e.2, incG a H s t0 h0 i j τ :=
    setIntegral_mono_set hIntG (ae_of_all _ fun τ => incG_nonneg a H s t0 h0 i j τ)
      (ae_of_all _ fun τ hτ => hJsub hτ)
  have hmono2 : ∫ τ in Ioo (max e.1 (te - h0/4)) (min e.2 (te + h0/4)), (U/32) ≤
      ∫ τ in Ioo (max e.1 (te - h0/4)) (min e.2 (te + h0/4)), incG a H s t0 h0 i j τ :=
    setIntegral_mono_on (integrableOn_const measure_Ioo_lt_top.ne)
      (hIntG.mono_set hJsub) measurableSet_Ioo hpt
  have hconst : ∫ τ in Ioo (max e.1 (te - h0/4)) (min e.2 (te + h0/4)), (U/32) =
      (U/32) * (min e.2 (te + h0/4) - max e.1 (te - h0/4)) := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioo,
      ENNReal.toReal_ofReal (by linarith)]
    ring
  calc U^2/6400 = (U/32) * (U/200) := by ring
    _ ≤ (U/32) * (min e.2 (te + h0/4) - max e.1 (te - h0/4)) :=
        mul_le_mul_of_nonneg_left hJlen (by linarith)
    _ = ∫ τ in Ioo (max e.1 (te - h0/4)) (min e.2 (te + h0/4)), (U/32) := hconst.symm
    _ ≤ _ := hmono2
    _ ≤ _ := hmono1


theorem incG_sum_le {n : ℕ} (a : StressPaths n) (H s t h : ℝ) (i : Fin n)
    (T : Finset (Fin n)) (hT : ∀ j ∈ T, i ≠ j) (τ : ℝ) :
    ∑ j ∈ T, incG a H s t h i j τ ≤ tent t h τ * prefixLocalM a H s τ i := by
  by_cases hτ : τ ∈ Icc 0 (H*s)
  · have hinc : ∀ j ∈ T, incG a H s t h i j τ = tent t h τ * (1 + scaledR a H τ i j) ^ (-3:ℝ) := by
      intro j _
      unfold incG
      rw [indicator_of_mem hτ]
    rw [Finset.sum_congr rfl hinc, ← Finset.mul_sum]
    unfold prefixLocalM
    rw [if_pos hτ]
    unfold localCountM
    refine mul_le_mul_of_nonneg_left ?_ (le_max_left _ _)
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro j hj
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hT j hj⟩
    · intro k _ _
      exact Real.rpow_nonneg (by linarith [scaledR_nonneg a H τ i k]) _
  · have hz : ∀ j ∈ T, incG a H s t h i j τ = 0 := by
      intro j _
      unfold incG
      rw [indicator_of_notMem hτ]
    rw [Finset.sum_eq_zero hz]
    unfold prefixLocalM
    rw [if_neg hτ, mul_zero]

theorem inc_fiber_le {n : ℕ} {a : StressPaths n} (H s rho : ℝ) (i : Fin n)
    (F : Finset (Fin n × (ℝ × ℝ)))
    (hr : ∀ x ∈ F, retainedExcursion a H s rho i x.1 x.2) (j : Fin n) (t h τ : ℝ) :
    ∑ x ∈ F.filter (fun x => x.1 = j), (Ioo x.2.1 x.2.2).indicator (incG a H s t h i x.1) τ ≤
      incG a H s t h i j τ := by
  have hD : ∀ x ∈ F.filter (fun x => x.1 = j),
      DeepExcursion (fun τ => scaledR a H τ i j) (H*s) rho x.2 := by
    intro x hx
    obtain ⟨hxF, hxj⟩ := Finset.mem_filter.1 hx
    have hrx := hr x hxF
    rw [hxj] at hrx
    obtain ⟨hD, -, -⟩ := hrx
    exact hD
  have hdisj : ∀ x ∈ F.filter (fun x => x.1 = j), ∀ y ∈ F.filter (fun x => x.1 = j),
      x ≠ y → Disjoint (Ioo x.2.1 x.2.2) (Ioo y.2.1 y.2.2) := by
    intro x hx y hy hxy
    have hne : x.2 ≠ y.2 := by
      intro hxy2
      apply hxy
      exact Prod.ext ((Finset.mem_filter.1 hx).2.trans (Finset.mem_filter.1 hy).2.symm) hxy2
    exact inc_deep_disjoint (hD x hx) (hD y hy) hne
  have e1 : ∑ x ∈ F.filter (fun x => x.1 = j), (Ioo x.2.1 x.2.2).indicator (incG a H s t h i x.1) τ
      = ∑ x ∈ F.filter (fun x => x.1 = j),
          incG a H s t h i j τ * (Ioo x.2.1 x.2.2).indicator (fun _ => (1:ℝ)) τ := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [(Finset.mem_filter.1 hx).2]
    by_cases hm : τ ∈ Ioo x.2.1 x.2.2
    · rw [indicator_of_mem hm, indicator_of_mem hm, mul_one]
    · rw [indicator_of_notMem hm, indicator_of_notMem hm, mul_zero]
  have e2 : ∑ x ∈ F.filter (fun x => x.1 = j), incG a H s t h i j τ * (Ioo x.2.1 x.2.2).indicator (fun _ => (1:ℝ)) τ
      = incG a H s t h i j τ * ∑ x ∈ F.filter (fun x => x.1 = j), (Ioo x.2.1 x.2.2).indicator (fun _ => (1:ℝ)) τ :=
    (Finset.mul_sum _ _ _).symm
  have e3 := inc_sum_indicator_le_one (F.filter (fun x => x.1 = j)) (fun x => Ioo x.2.1 x.2.2) hdisj τ
  have e4 := mul_le_mul_of_nonneg_left e3 (incG_nonneg a H s t h i j τ)
  rw [e1, e2]
  linarith [e4]

theorem inc_core {n : ℕ} {p : StressParams} {a : StressPaths n} (ha : StressData p a)
    (H s rho : ℝ) (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (hrho : rho ∈ Icc (1/2:ℝ) 1)
    (i : Fin n) (jScale cCell : ℤ) (F : Finset (Fin n × (ℝ × ℝ)))
    (hF : ∀ x ∈ F, i < x.1 ∧ retainedExcursion a H s rho i x.1 x.2 ∧ longPassage p a H s i x.2 ∧
      ∃ t ∈ Icc x.2.1 x.2.2, heightIndex (tentHeight p a H s t i) = jScale ∧
        longCellIndex (heightUnit jScale) t = cCell) :
    (F.card : ℝ) ≤ 6400 * tentEta p / (ell p H * (heightUnit jScale)^2) := by
  have hH0 := speed_pos hH
  have hL0 := ell_pos ha H hH0
  have hE0 := tentEta_pos ha
  have hk : (0:ℝ) < p.k := by
    have hv := ha.valid
    unfold StressParams.Valid at hv
    obtain ⟨-, hk1, -⟩ := hv
    have : (1:ℝ) ≤ p.k := by exact_mod_cast hk1
    linarith
  have hRHS0 : 0 ≤ 6400 * tentEta p / (ell p H * (heightUnit jScale)^2) :=
    div_nonneg (mul_nonneg (by norm_num) hE0.le) (mul_nonneg hL0.le (sq_nonneg _))
  rcases F.eq_empty_or_nonempty with hFe | ⟨x0, hx0⟩
  · rw [hFe, Finset.card_empty, Nat.cast_zero]
    exact hRHS0
  obtain ⟨U, hU⟩ : ∃ U, heightUnit jScale = U := ⟨_, rfl⟩
  rw [hU]
  simp only [hU] at hF ⊢
  have hUpos : 0 < U := by
    rw [← hU]
    unfold heightUnit
    positivity
  obtain ⟨hlip, hfac⟩ := tent_height_facts p a ha H s hH hs i
  have hpos : ∀ t, 0 < tentHeight p a H s t i := fun t =>
    lt_of_lt_of_le (Real.sqrt_pos.2 (div_pos hE0 (mul_pos hk hL0))) (hfac t).1
  have hLval : ∀ V : ℝ, cellLength V = V/12800 := fun V => by
    unfold cellLength longTheta
    ring
  obtain ⟨t0, ht0⟩ : ∃ t0, t0 = longCellMid U cCell := ⟨_, rfl⟩
  have hcl : ∀ te : ℝ, longCellIndex U te = cCell → |te - t0| ≤ U/25600 := by
    intro te hte
    rw [ht0]
    have := inc_cell_close U te hUpos cCell hte
    rw [hLval] at this
    linarith
  obtain ⟨-, -, -, tx0, htx0, hi0, hc0⟩ := hF x0 hx0
  have hU0 : U ≤ tentHeight p a H s tx0 i := by
    rw [← hU]
    exact inc_height_ge_unit (hpos tx0) hi0
  have hdist := hlip.dist_le_mul t0 tx0
  simp only [Real.dist_eq, NNReal.coe_one, one_mul] at hdist
  have hcl' : |t0 - tx0| ≤ U/25600 := by
    rw [abs_sub_comm]
    exact hcl tx0 hc0
  have hd := le_trans hdist hcl'
  obtain ⟨hdA, hdB⟩ := abs_le.1 hd
  obtain ⟨h0, hh0def⟩ : ∃ h0, h0 = tentHeight p a H s t0 i := ⟨_, rfl⟩
  have hh0 : U/2 ≤ h0 := by
    rw [hh0def]
    linarith
  have hedge : ∀ x ∈ F, U^2/6400 ≤ ∫ τ in Ioo x.2.1 x.2.2, incG a H s t0 h0 i x.1 τ := by
    intro x hx
    obtain ⟨hxi, hxr, hxl, te, hte, hte_i, hte_c⟩ := hF x hx
    have hlen : U/200 ≤ x.2.2 - x.2.1 := by
      have h1 := inc_longPassage_len hlip hxl te hte
      have h2 := inc_height_ge_unit (hpos te) hte_i
      rw [hU] at h2
      linarith
    have hte0 : |te - t0| ≤ h0/4 := by
      have := hcl te hte_c
      linarith
    exact inc_edge_integral_lower ha H s rho hH0 hs hrho i x.1 hxi x.2 hxr te t0
      h0 U hUpos hte hte0 hh0 hlen
  have hr' : ∀ x ∈ F, retainedExcursion a H s rho i x.1 x.2 := fun x hx => (hF x hx).2.1
  have hh0nn : 0 ≤ h0 := by linarith
  have hcard : ∑ x ∈ F, U^2/6400 ≤ ∑ x ∈ F, ∫ τ in Ioo x.2.1 x.2.2, incG a H s t0 h0 i x.1 τ :=
    Finset.sum_le_sum hedge
  rw [Finset.sum_const, nsmul_eq_mul] at hcard
  have hint : ∀ x ∈ F, IntegrableOn (incG a H s t0 h0 i x.1) (Ioo x.2.1 x.2.2) := fun x hx =>
    (incG_integrable ha H s t0 h0 hH0 hs i x.1 (ne_of_lt (hF x hx).1) hh0nn).integrableOn
  have hexch : ∑ x ∈ F, ∫ τ in Ioo x.2.1 x.2.2, incG a H s t0 h0 i x.1 τ
      = ∫ τ, ∑ x ∈ F, (Ioo x.2.1 x.2.2).indicator (incG a H s t0 h0 i x.1) τ := by
    rw [integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro x _
      rw [integral_indicator measurableSet_Ioo]
    · intro x hx
      exact (integrable_indicator_iff measurableSet_Ioo).2 (hint x hx)
  have hpt : ∀ τ, ∑ x ∈ F, (Ioo x.2.1 x.2.2).indicator (incG a H s t0 h0 i x.1) τ
      ≤ tent t0 h0 τ * prefixLocalM a H s τ i := by
    intro τ
    have hmaps : ∀ x ∈ F, x.1 ∈ F.image Prod.fst := fun x hx => Finset.mem_image_of_mem _ hx
    have hfib := Finset.sum_fiberwise_of_maps_to (s := F) (t := F.image Prod.fst) (g := Prod.fst)
      hmaps (fun x => (Ioo x.2.1 x.2.2).indicator (incG a H s t0 h0 i x.1) τ)
    rw [← hfib]
    refine le_trans (Finset.sum_le_sum fun j _ => inc_fiber_le H s rho i F hr' j t0 h0 τ) ?_
    refine incG_sum_le a H s t0 h0 i (F.image Prod.fst) ?_ τ
    intro j hj
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hj
    exact ne_of_lt (hF x hx).1
  have hnn : 0 ≤ᵐ[volume] (fun τ => ∑ x ∈ F, (Ioo x.2.1 x.2.2).indicator (incG a H s t0 h0 i x.1) τ) :=
    ae_of_all _ fun τ => Finset.sum_nonneg fun x _ =>
      indicator_nonneg (fun τ _ => incG_nonneg a H s t0 h0 i x.1 τ) τ
  have hg : Integrable (fun τ => tent t0 h0 τ * prefixLocalM a H s τ i) volume :=
    tentK_int (fun u => prefixLocalM a H s u i) n (prefixLocalM_aesm p a ha H s hH0 hs i)
      (fun u => by
        rw [abs_of_nonneg (prefixLocalM_nonneg a H s u i)]
        exact prefixLocalM_le a H s u i) t0 h0 h0 hh0nn le_rfl
  have hmain : (F.card:ℝ) * (U^2/6400) ≤ ∫ τ, tent t0 h0 τ * prefixLocalM a H s τ i := by
    calc (F.card:ℝ) * (U^2/6400) ≤ ∑ x ∈ F, ∫ τ in Ioo x.2.1 x.2.2, incG a H s t0 h0 i x.1 τ := hcard
      _ = ∫ τ, ∑ x ∈ F, (Ioo x.2.1 x.2.2).indicator (incG a H s t0 h0 i x.1) τ := hexch
      _ ≤ ∫ τ, tent t0 h0 τ * prefixLocalM a H s τ i :=
          integral_mono_of_nonneg hnn hg (ae_of_all _ hpt)
  have hI := (tent_height_facts p a ha H s hH hs i).2 t0 |>.2.2.1
  rw [← hh0def] at hI
  rw [le_div_iff₀ (by positivity)]
  calc (F.card:ℝ) * (ell p H * U^2) = 6400 * (ell p H * ((F.card:ℝ) * (U^2/6400))) := by ring
    _ ≤ 6400 * (ell p H * ∫ τ, tent t0 h0 τ * prefixLocalM a H s τ i) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmain hL0.le) (by norm_num)
    _ ≤ 6400 * tentEta p := mul_le_mul_of_nonneg_left hI (by norm_num)

/-- G3: the number of excursions with a possible centre in the same cell.
Every edge counted at most twice per companion in the proof. -/
theorem observation_incidence :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
      ∀ H s rho, speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 →
      ∀ (i : Fin n) (jScale cCell : ℤ),
        (∑ j, ∑' e : ℝ × ℝ,
          if i < j ∧ retainedExcursion a H s rho i j e ∧ longPassage p a H s i e ∧
            (∃ t ∈ Icc e.1 e.2, heightIndex (tentHeight p a H s t i)=jScale ∧
              longCellIndex (heightUnit jScale) t=cCell) then (1:ℝ≥0∞) else 0) ≤
          ENNReal.ofReal (C*tentEta p/(ell p H*(heightUnit jScale)^2)) := by
  refine ⟨6400, by norm_num, ?_⟩
  intro n p a ha H s rho hH hs hrho i jScale cCell
  have hswap : ∀ (g : Fin n → ℝ × ℝ → ℝ≥0∞), ∑ j, ∑' e, g j e = ∑' x : Fin n × (ℝ × ℝ), g x.1 x.2 := by
    intro g
    rw [ENNReal.tsum_prod]
    simp only [tsum_fintype]
  refine le_trans (le_of_eq (hswap _)) ?_
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun G => ?_
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  refine inc_core ha H s rho hH hs hrho i jScale cCell _ ?_
  intro x hx
  exact (Finset.mem_filter.1 hx).2

/-- G4: all boundary/exterior/fast-observer/velocity-variation exclusions
charged by D4, D10, D11 and G3 incidence. -/
theorem long_discard_budget (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ C A : ℝ, 0 < C ∧ 0 ≤ A ∧ ∃ N₀ : ℕ, ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
    ∀ (P : CoordinateProj d) H s rho, (d=1 ∨ d=2) → speedScale p H →
    s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 → ∀ tests : FrameTests d, tests.Valid →
    levelBudget p a P H s rho tests (fun i j e =>
      longPassage p a H s i e ∧ ¬cleanLong p a H s i j e) ≤
      ENNReal.ofReal (C*(logScale p.N)^A*ell p H*(stressJReal p a s)^2) := by
  sorry

noncomputable def observationRadius (p : StressParams) (c : ℝ) : ℝ :=
  c*(tentEta p)^(p.sigma⁻¹)

/-- G5: full-force relative acceleration on a bounded relative ball, uniform
in all absolute velocities and common translations. -/
theorem full_relative_force (R : ℝ) (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    StressData p a → ∀ full : FullStress p a, full.Valid p a →
    ∀ H s τ, speedScale p H → s ∈ Icc 0 p.T → τ ∈ Icc 0 (H*s) →
    ∀ i j, scaledR a H τ i j ≤ R →
      ‖scaledAccel p a H τ i-scaledAccel p a H τ j‖ ≤
        C*ell p H*prefixFullM p a full H s τ i := by
  refine ⟨((1 + R)^3 + (2 * (1 + (2*R+2))^3 + 384 * R)), by positivity, ?_⟩
  intro n p a ha full hfull H s τ hH hs hτ i j hR'
  obtain ⟨-, -, -, -, -, hσ, hσ1, hlam, -⟩ := ha.valid
  obtain ⟨jj, hHj, hH1, -⟩ := hH
  have hH0 : 0 < H := by linarith
  have hell : 0 ≤ ell p H := by unfold ell; exact div_nonneg hlam.le (sq_nonneg _)
  have hCnn : (0:ℝ) ≤ ((1 + R)^3 + (2 * (1 + (2*R+2))^3 + 384 * R)) := by positivity
  have hpre_nonneg : 0 ≤ prefixFullM p a full H s τ i := by
    unfold prefixFullM
    split_ifs
    · unfold localCountM
      exact Finset.sum_nonneg fun k _ => Real.rpow_nonneg (by unfold scaledR relR; positivity) _
  by_cases hij : i = j
  · subst hij
    rw [sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg hCnn hell) hpre_nonneg
  have hts : τ / H ≤ s := by rw [div_le_iff₀ hH0]; linarith [hτ.2, mul_comm H s]
  have ht0 : τ / H ∈ Icc 0 p.T := ⟨div_nonneg hτ.1 hH0.le, hts.trans hs.2⟩
  set t0 := τ / H with ht0def
  have hx : ∀ k, a.x t0 k = full.paths.x t0 (full.embed k) := fun k => ((hfull.2 t0 ht0).2.2 k).1
  have hff : ∀ k, full.paths.f t0 k = 0 := fun k => ((hfull.2 t0 ht0).2.1 k).1
  have hacc : ∀ k, scaledAccel p a H τ k = (H^2)⁻¹ • dimAccel p full.paths t0 (full.embed k) := by
    intro k
    unfold scaledAccel
    rw [dimAccel_prefix_eq p a full.paths full.embed t0 k hx ((hfull.2 t0 ht0).2.2 k).2.2 (hff _)]
  have hS'form : prefixFullM p a full H s τ i = ∑ k ∈ Finset.univ.erase (full.embed i), (1 + ‖full.paths.x t0 (full.embed i) - full.paths.x t0 k‖) ^ (-3:ℝ) := by
    have hfilt : Finset.univ.filter (fun k : Fin p.N => full.embed i ≠ k)
        = Finset.univ.erase (full.embed i) := by
      ext k; simp [Finset.mem_erase, eq_comm]
    unfold prefixFullM localCountM
    rw [if_pos hτ, ← hfilt]
    rfl
  have hdiff : scaledAccel p a H τ i - scaledAccel p a H τ j
      = ell p H • ∑ k, (radF p.sigma (full.paths.x t0 (full.embed i) - full.paths.x t0 k) - radF p.sigma ((full.paths.x t0 (full.embed i) - full.paths.x t0 k) - (full.paths.x t0 (full.embed i) - full.paths.x t0 (full.embed j)))) := by
    have hw : ∀ k, full.paths.x t0 (full.embed j) - full.paths.x t0 k = (full.paths.x t0 (full.embed i) - full.paths.x t0 k) - (full.paths.x t0 (full.embed i) - full.paths.x t0 (full.embed j)) :=
      fun k => by abel
    rw [hacc i, hacc j, dimAccel_eq_sum p hσ full.paths t0 (full.embed i) (hff _),
      dimAccel_eq_sum p hσ full.paths t0 (full.embed j) (hff _)]
    simp only [hw, ell, Finset.sum_sub_distrib]
    module
  have hXle : ‖full.paths.x t0 (full.embed i) - full.paths.x t0 (full.embed j)‖ ≤ R := by
    have h1 : scaledR a H τ i j = ‖full.paths.x t0 (full.embed i) - full.paths.x t0 (full.embed j)‖ := by
      show ‖a.x t0 i - a.x t0 j‖ = _
      rw [hx i, hx j]
    rw [← h1]; exact hR'
  have hJmem : full.embed j ∈ Finset.univ.erase (full.embed i) :=
    Finset.mem_erase.2 ⟨fun h => hij (full.embed.injective h).symm, Finset.mem_univ _⟩
  have hGI : ‖(radF p.sigma (full.paths.x t0 (full.embed i) - full.paths.x t0 (full.embed i)) - radF p.sigma ((full.paths.x t0 (full.embed i) - full.paths.x t0 (full.embed i)) - (full.paths.x t0 (full.embed i) - full.paths.x t0 (full.embed j))))‖ ≤ 1 := by
    rw [sub_self]
    have h0 : radF p.sigma (0 : Pos) = 0 := by simp [radF]
    rw [h0, zero_sub, norm_neg]
    exact radF_norm_le_one p.sigma hσ hσ1 _
  have hterm_J : 1 ≤ (1 + R)^3 * (1 + ‖full.paths.x t0 (full.embed i) - full.paths.x t0 (full.embed j)‖) ^ (-3:ℝ) := by
    rw [rpow_neg3_eq _ (by positivity), ← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    have : (1 + ‖full.paths.x t0 (full.embed i) - full.paths.x t0 (full.embed j)‖)^3 ≤ (1 + R)^3 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 3
    linarith
  have hJle : (1 + ‖full.paths.x t0 (full.embed i) - full.paths.x t0 (full.embed j)‖) ^ (-3:ℝ) ≤ ∑ k ∈ Finset.univ.erase (full.embed i), (1 + ‖full.paths.x t0 (full.embed i) - full.paths.x t0 k‖) ^ (-3:ℝ) :=
    Finset.single_le_sum (f := fun k => (1 + ‖full.paths.x t0 (full.embed i) - full.paths.x t0 k‖) ^ (-3:ℝ))
      (fun k _ => Real.rpow_nonneg (by positivity) _) hJmem
  have hGI_S : ‖(radF p.sigma (full.paths.x t0 (full.embed i) - full.paths.x t0 (full.embed i)) - radF p.sigma ((full.paths.x t0 (full.embed i) - full.paths.x t0 (full.embed i)) - (full.paths.x t0 (full.embed i) - full.paths.x t0 (full.embed j))))‖ ≤ (1 + R)^3 * ∑ k ∈ Finset.univ.erase (full.embed i), (1 + ‖full.paths.x t0 (full.embed i) - full.paths.x t0 k‖) ^ (-3:ℝ) :=
    hGI.trans (hterm_J.trans (mul_le_mul_of_nonneg_left hJle (by positivity)))
  have herase_bound : ∑ k ∈ Finset.univ.erase (full.embed i), ‖(radF p.sigma (full.paths.x t0 (full.embed i) - full.paths.x t0 k) - radF p.sigma ((full.paths.x t0 (full.embed i) - full.paths.x t0 k) - (full.paths.x t0 (full.embed i) - full.paths.x t0 (full.embed j))))‖
      ≤ (2 * (1 + (2*R+2))^3 + 384 * R) * ∑ k ∈ Finset.univ.erase (full.embed i), (1 + ‖full.paths.x t0 (full.embed i) - full.paths.x t0 k‖) ^ (-3:ℝ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => radF_pointwise p.sigma R hσ hσ1 hR _ _ hXle
  have hfin : ‖∑ k, (radF p.sigma (full.paths.x t0 (full.embed i) - full.paths.x t0 k) - radF p.sigma ((full.paths.x t0 (full.embed i) - full.paths.x t0 k) - (full.paths.x t0 (full.embed i) - full.paths.x t0 (full.embed j))))‖ ≤ ((1 + R)^3 + (2 * (1 + (2*R+2))^3 + 384 * R)) * ∑ k ∈ Finset.univ.erase (full.embed i), (1 + ‖full.paths.x t0 (full.embed i) - full.paths.x t0 k‖) ^ (-3:ℝ) := by
    calc ‖∑ k, (radF p.sigma (full.paths.x t0 (full.embed i) - full.paths.x t0 k) - radF p.sigma ((full.paths.x t0 (full.embed i) - full.paths.x t0 k) - (full.paths.x t0 (full.embed i) - full.paths.x t0 (full.embed j))))‖ ≤ ∑ k, ‖(radF p.sigma (full.paths.x t0 (full.embed i) - full.paths.x t0 k) - radF p.sigma ((full.paths.x t0 (full.embed i) - full.paths.x t0 k) - (full.paths.x t0 (full.embed i) - full.paths.x t0 (full.embed j))))‖ := norm_sum_le _ _
      _ = ‖(radF p.sigma (full.paths.x t0 (full.embed i) - full.paths.x t0 (full.embed i)) - radF p.sigma ((full.paths.x t0 (full.embed i) - full.paths.x t0 (full.embed i)) - (full.paths.x t0 (full.embed i) - full.paths.x t0 (full.embed j))))‖ + ∑ k ∈ Finset.univ.erase (full.embed i), ‖(radF p.sigma (full.paths.x t0 (full.embed i) - full.paths.x t0 k) - radF p.sigma ((full.paths.x t0 (full.embed i) - full.paths.x t0 k) - (full.paths.x t0 (full.embed i) - full.paths.x t0 (full.embed j))))‖ :=
          (Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (full.embed i))).symm
      _ ≤ (1 + R)^3 * ∑ k ∈ Finset.univ.erase (full.embed i), (1 + ‖full.paths.x t0 (full.embed i) - full.paths.x t0 k‖) ^ (-3:ℝ) + (2 * (1 + (2*R+2))^3 + 384 * R) * ∑ k ∈ Finset.univ.erase (full.embed i), (1 + ‖full.paths.x t0 (full.embed i) - full.paths.x t0 k‖) ^ (-3:ℝ) := add_le_add hGI_S herase_bound
      _ = ((1 + R)^3 + (2 * (1 + (2*R+2))^3 + 384 * R)) * ∑ k ∈ Finset.univ.erase (full.embed i), (1 + ‖full.paths.x t0 (full.embed i) - full.paths.x t0 k‖) ^ (-3:ℝ) := by ring
  rw [hdiff, norm_smul, Real.norm_of_nonneg hell, hS'form]
  calc ell p H * ‖∑ k, (radF p.sigma (full.paths.x t0 (full.embed i) - full.paths.x t0 k) - radF p.sigma ((full.paths.x t0 (full.embed i) - full.paths.x t0 k) - (full.paths.x t0 (full.embed i) - full.paths.x t0 (full.embed j))))‖ ≤ ell p H * (((1 + R)^3 + (2 * (1 + (2*R+2))^3 + 384 * R)) * ∑ k ∈ Finset.univ.erase (full.embed i), (1 + ‖full.paths.x t0 (full.embed i) - full.paths.x t0 k‖) ^ (-3:ℝ)) :=
        mul_le_mul_of_nonneg_left hfin hell
    _ = ((1 + R)^3 + (2 * (1 + (2*R+2))^3 + 384 * R)) * ell p H * ∑ k ∈ Finset.univ.erase (full.embed i), (1 + ‖full.paths.x t0 (full.embed i) - full.paths.x t0 k‖) ^ (-3:ℝ) := by ring

/-- G5: length of chords, using the actual all-label repulsive force and
the tent negative budget. -/
theorem long_chord_lower (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
    ∀ full : FullStress p a, full.Valid p a →
    ∀ H s rho, speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 →
    negativeTentBudget p a full H s rho →
    ∀ i j e, i < j → retainedExcursion a H s rho i j e → longPassage p a H s i e →
      cleanLong p a H s i j e → ∀ t ∈ Icc e.1 e.2,
      observations p a H s t i {z | scaledR a H z.1 i z.2 ≤ observationRadius p c} ≤
        ENNReal.ofReal obsKappa := by
  sorry

def observationFilter {n : ℕ} (p : StressParams) (a : StressPaths n)
    (H s t c : ℝ) (i : Fin n) : Set (ℝ × Fin n) :=
  {z | z.1 ∈ Icc 0 (H*s) ∧ z.2 ≠ i ∧
    logScale p.N^2 ≤ tent t (tentHeight p a H s t i) z.1 ∧
    ‖scaledW a H z.1 i z.2‖ ≤ 1 ∧ observationRadius p c < scaledR a H z.1 i z.2}

noncomputable def normalizedObservation {n : ℕ} (p : StressParams) (a : StressPaths n)
    (H s t c : ℝ) (i : Fin n) : Measure (ℝ × Fin n) :=
  let ν := (observations p a H s t i).restrict (observationFilter p a H s t c i)
  (ν univ)⁻¹ • ν

theorem norm_meas_le {g : ℝ → ℝ} {S : Set ℝ} (hS : MeasurableSet S) (hg : ContinuousOn g S)
    (c : ℝ) : MeasurableSet {u | u ∈ S ∧ g u ≤ c} := by
  have hm : Measurable (S.piecewise g (fun _ => 0)) :=
    ContinuousOn.measurable_piecewise hg continuousOn_const hS
  have hset : {u | u ∈ S ∧ g u ≤ c} = S ∩ {u | S.piecewise g (fun _ => 0) u ≤ c} := by
    ext u
    by_cases hu : u ∈ S
    · simp [hu, Set.piecewise]
    · simp [hu]
  rw [hset]
  exact hS.inter (measurableSet_le hm measurable_const)

theorem norm_meas_lt {g : ℝ → ℝ} {S : Set ℝ} (hS : MeasurableSet S) (hg : ContinuousOn g S)
    (c : ℝ) : MeasurableSet {u | u ∈ S ∧ c < g u} := by
  have hm : Measurable (S.piecewise g (fun _ => 0)) :=
    ContinuousOn.measurable_piecewise hg continuousOn_const hS
  have hset : {u | u ∈ S ∧ c < g u} = S ∩ {u | c < S.piecewise g (fun _ => 0) u} := by
    ext u
    by_cases hu : u ∈ S
    · simp [hu, Set.piecewise]
    · simp [hu]
  rw [hset]
  exact hS.inter (measurableSet_lt measurable_const hm)

theorem norm_meas_z {n : ℕ} (S : Set ℝ) (hS : MeasurableSet S) (i : Fin n)
    (P : ℝ → Fin n → Prop) (hP : ∀ k, MeasurableSet {u | u ∈ S ∧ P u k}) :
    MeasurableSet {z : ℝ × Fin n | z.1 ∈ S ∧ z.2 ≠ i ∧ P z.1 z.2} := by
  have hset : {z : ℝ × Fin n | z.1 ∈ S ∧ z.2 ≠ i ∧ P z.1 z.2} =
      ⋃ k : Fin n, ({u | u ∈ S ∧ P u k} ∩ (if k = i then ∅ else univ)) ×ˢ ({k} : Set (Fin n)) := by
    ext ⟨u, k⟩
    by_cases hk : k = i <;> simp [hk]
  rw [hset]
  refine MeasurableSet.iUnion fun k => ?_
  refine MeasurableSet.prod ?_ (measurableSet_singleton k)
  by_cases hk : k = i
  · simp [hk]
  · simp only [hk, if_false]
    exact (hP k).inter MeasurableSet.univ

theorem scaledW_continuousOn {n : ℕ} {p : StressParams} {a : StressPaths n} (ha : StressData p a)
    (H s : ℝ) (hH : 0 < H) (hs : s ∈ Icc 0 p.T) (i j : Fin n) :
    ContinuousOn (fun u => ‖scaledW a H u i j‖) (Icc 0 (H*s)) := by
  have hmaps : MapsTo (fun u : ℝ => u / H) (Icc 0 (H*s)) (Icc 0 p.T) := by
    intro u hu
    refine ⟨div_nonneg hu.1 hH.le, ?_⟩
    have h1 : u / H ≤ s := by
      rw [div_le_iff₀ hH]
      linarith [hu.2, mul_comm H s]
    exact h1.trans hs.2
  have hvi : ContinuousOn (fun u : ℝ => a.v (u/H) i) (Icc 0 (H*s)) :=
    (ha.continuous_v i).comp (continuous_id.div_const H).continuousOn hmaps
  have hvj : ContinuousOn (fun u : ℝ => a.v (u/H) j) (Icc 0 (H*s)) :=
    (ha.continuous_v j).comp (continuous_id.div_const H).continuousOn hmaps
  have hc1 : ContinuousOn (fun u : ℝ => H⁻¹ • a.v (u/H) i) (Icc 0 (H*s)) :=
    hvi.const_smul (H⁻¹)
  have hc2 : ContinuousOn (fun u : ℝ => H⁻¹ • a.v (u/H) j) (Icc 0 (H*s)) :=
    hvj.const_smul (H⁻¹)
  have hW : ContinuousOn (fun u : ℝ => scaledW a H u i j) (Icc 0 (H*s)) := by
    unfold scaledW scaledV
    exact hc1.sub hc2
  exact hW.norm


theorem norm_meas_ge {g : ℝ → ℝ} {S : Set ℝ} (hS : MeasurableSet S) (hg : ContinuousOn g S)
    (c : ℝ) : MeasurableSet {u | u ∈ S ∧ c ≤ g u} := by
  have hm : Measurable (S.piecewise g (fun _ => 0)) :=
    ContinuousOn.measurable_piecewise hg continuousOn_const hS
  have hset : {u | u ∈ S ∧ c ≤ g u} = S ∩ {u | c ≤ S.piecewise g (fun _ => 0) u} := by
    ext u
    by_cases hu : u ∈ S
    · simp [hu, Set.piecewise]
    · simp [hu]
  rw [hset]
  exact hS.inter (measurableSet_le measurable_const hm)

theorem norm_meas_lt' {g : ℝ → ℝ} {S : Set ℝ} (hS : MeasurableSet S) (hg : ContinuousOn g S)
    (c : ℝ) : MeasurableSet {u | u ∈ S ∧ g u < c} := by
  have hm : Measurable (S.piecewise g (fun _ => 0)) :=
    ContinuousOn.measurable_piecewise hg continuousOn_const hS
  have hset : {u | u ∈ S ∧ g u < c} = S ∩ {u | S.piecewise g (fun _ => 0) u < c} := by
    ext u
    by_cases hu : u ∈ S
    · simp [hu, Set.piecewise]
    · simp [hu]
  rw [hset]
  exact hS.inter (measurableSet_lt hm measurable_const)

theorem norm_meas_and {S : Set ℝ} (X Y : ℝ → Prop)
    (hX : MeasurableSet {u | u ∈ S ∧ X u}) (hY : MeasurableSet {u | u ∈ S ∧ Y u}) :
    MeasurableSet {u | u ∈ S ∧ (X u ∧ Y u)} := by
  have hset : {u | u ∈ S ∧ (X u ∧ Y u)} = {u | u ∈ S ∧ X u} ∩ {u | u ∈ S ∧ Y u} := by
    ext u
    simp only [mem_setOf_eq, mem_inter_iff]
    tauto
  rw [hset]
  exact hX.inter hY

theorem norm_meas_filter {n : ℕ} {p : StressParams} {a : StressPaths n} (ha : StressData p a)
    (H s t c : ℝ) (hH : 0 < H) (hs : s ∈ Icc 0 p.T) (i : Fin n) :
    MeasurableSet (observationFilter p a H s t c i) := by
  unfold observationFilter
  refine norm_meas_z (Icc 0 (H*s)) measurableSet_Icc i
    (fun u k => logScale p.N^2 ≤ tent t (tentHeight p a H s t i) u ∧
      ‖scaledW a H u i k‖ ≤ 1 ∧ observationRadius p c < scaledR a H u i k) (fun k => ?_)
  have hT : ContinuousOn (fun u => tent t (tentHeight p a H s t i) u) (Icc 0 (H*s)) :=
    (by unfold tent; fun_prop : Continuous (fun u => tent t (tentHeight p a H s t i) u)).continuousOn
  refine norm_meas_and _ _ (norm_meas_ge (g := fun u => tent t (tentHeight p a H s t i) u)
    measurableSet_Icc hT _) (norm_meas_and _ _ ?_ ?_)
  · exact norm_meas_le (g := fun u => ‖scaledW a H u i k‖) measurableSet_Icc
      (scaledW_continuousOn ha H s hH hs i k) 1
  · exact norm_meas_lt (g := fun u => scaledR a H u i k) measurableSet_Icc
      (scaledR_continuousOn p a ha H s hH hs i k) _

theorem norm_meas_tentSmall {n : ℕ} {p : StressParams} {a : StressPaths n} (ha : StressData p a)
    (H s t : ℝ) (hH : 0 < H) (hs : s ∈ Icc 0 p.T) (i : Fin n) :
    MeasurableSet {z : ℝ × Fin n | z.1 ∈ Icc 0 (H*s) ∧ z.2 ≠ i ∧
      tent t (tentHeight p a H s t i) z.1 < logScale p.N^2} := by
  refine norm_meas_z (Icc 0 (H*s)) measurableSet_Icc i
    (fun u _ => tent t (tentHeight p a H s t i) u < logScale p.N^2) (fun k => ?_)
  have hT : ContinuousOn (fun u => tent t (tentHeight p a H s t i) u) (Icc 0 (H*s)) :=
    (by unfold tent; fun_prop : Continuous (fun u => tent t (tentHeight p a H s t i) u)).continuousOn
  exact norm_meas_lt' (g := fun u => tent t (tentHeight p a H s t i) u) measurableSet_Icc hT _


theorem norm_tent_small_mem (t h x L : ℝ) (hx : 0 < tent t h x) (hL : tent t h x < L) :
    x ∈ Icc (t - h) (t - h + L) ∪ Icc (t + h - L) (t + h) := by
  unfold tent at hx hL
  have hpos : 0 < h - |x - t| := by
    by_contra hc
    push_neg at hc
    have : max 0 (h - |x - t|) = 0 := max_eq_left hc
    linarith
  rw [max_eq_right hpos.le] at hL
  have hab : |x - t| < h := by linarith
  have hab2 : h - L < |x - t| := by linarith
  rcases le_total 0 (x - t) with h0 | h0
  · rw [abs_of_nonneg h0] at hab hab2
    right
    constructor <;> linarith
  · rw [abs_of_nonpos h0] at hab hab2
    left
    constructor <;> linarith

theorem norm_tentSmall_bound {n : ℕ} {p : StressParams} {a : StressPaths n} (ha : StressData p a)
    (H s t : ℝ) (hH : 0 < H) (hs : s ∈ Icc 0 p.T) (i : Fin n) :
    observations p a H s t i {z : ℝ × Fin n | z.1 ∈ Icc 0 (H*s) ∧ z.2 ≠ i ∧
      tent t (tentHeight p a H s t i) z.1 < logScale p.N^2} ≤
    ENNReal.ofReal (ell p H / tentEta p * n * logScale p.N^2 * (2 * logScale p.N^2)) := by
  have hAm := norm_meas_tentSmall ha H s t hH hs i
  have hLq0 : 0 ≤ logScale p.N^2 := sq_nonneg _
  have hcoef : 0 ≤ ell p H / tentEta p := div_nonneg (ell_pos ha H hH).le (tentEta_pos ha).le
  have hIm : MeasurableSet (Icc (t - tentHeight p a H s t i) (t - tentHeight p a H s t i + logScale p.N^2)
      ∪ Icc (t + tentHeight p a H s t i - logScale p.N^2) (t + tentHeight p a H s t i)) :=
    measurableSet_Icc.union measurableSet_Icc
  have hvol : volume (Icc (t - tentHeight p a H s t i) (t - tentHeight p a H s t i + logScale p.N^2)
      ∪ Icc (t + tentHeight p a H s t i - logScale p.N^2) (t + tentHeight p a H s t i))
      ≤ ENNReal.ofReal (2 * logScale p.N^2) := by
    refine (measure_union_le _ _).trans ?_
    rw [Real.volume_Icc, Real.volume_Icc]
    have e1 : (t - tentHeight p a H s t i + logScale p.N^2) - (t - tentHeight p a H s t i)
        = logScale p.N^2 := by ring
    have e2 : (t + tentHeight p a H s t i) - (t + tentHeight p a H s t i - logScale p.N^2)
        = logScale p.N^2 := by ring
    rw [e1, e2, ← ENNReal.ofReal_add hLq0 hLq0]
    apply le_of_eq
    congr 1
    ring
  have hmeasF : Measurable (fun z => ENNReal.ofReal (observationDensity p a H s t i z)) := by
    apply Measurable.ennreal_ofReal
    apply measurable_from_prod_countable_left
    intro k
    exact observationDensity_section_measurable p a ha H s t hH hs i k
  have hmeasInd := hmeasF.indicator hAm
  have hX0 : 0 ≤ ell p H / tentEta p * n * logScale p.N^2 := by positivity
  have key : ∀ x : ℝ, ∑ k : Fin n,
      {z : ℝ × Fin n | z.1 ∈ Icc 0 (H*s) ∧ z.2 ≠ i ∧
        tent t (tentHeight p a H s t i) z.1 < logScale p.N^2}.indicator
        (fun z => ENNReal.ofReal (observationDensity p a H s t i z)) (x, k)
      ≤ (Icc (t - tentHeight p a H s t i) (t - tentHeight p a H s t i + logScale p.N^2)
          ∪ Icc (t + tentHeight p a H s t i - logScale p.N^2) (t + tentHeight p a H s t i)).indicator
          (fun _ => ENNReal.ofReal (ell p H / tentEta p * n * logScale p.N^2)) x := by
    intro x
    by_cases hx : x ∈ (Icc (t - tentHeight p a H s t i) (t - tentHeight p a H s t i + logScale p.N^2)
          ∪ Icc (t + tentHeight p a H s t i - logScale p.N^2) (t + tentHeight p a H s t i))
    · rw [indicator_of_mem hx]
      by_cases hAx : x ∈ Icc 0 (H*s) ∧ tent t (tentHeight p a H s t i) x < logScale p.N^2
      · calc ∑ k : Fin n, {z : ℝ × Fin n | z.1 ∈ Icc 0 (H*s) ∧ z.2 ≠ i ∧
                tent t (tentHeight p a H s t i) z.1 < logScale p.N^2}.indicator
                  (fun z => ENNReal.ofReal (observationDensity p a H s t i z)) (x, k)
            ≤ ∑ k : Fin n, ENNReal.ofReal (observationDensity p a H s t i (x, k)) := by
              apply Finset.sum_le_sum
              intro k _
              by_cases hk : (x, k) ∈ {z : ℝ × Fin n | z.1 ∈ Icc 0 (H*s) ∧ z.2 ≠ i ∧
                  tent t (tentHeight p a H s t i) z.1 < logScale p.N^2}
              · rw [indicator_of_mem hk]
              · rw [indicator_of_notMem hk]
                exact zero_le
          _ = ENNReal.ofReal (ell p H / tentEta p *
                (tent t (tentHeight p a H s t i) x * prefixLocalM a H s x i)) := by
              rw [← dens_sum_eq p a H s t i x]
              exact (ENNReal.ofReal_sum_of_nonneg
                (fun k _ => observationDensity_nonneg p a ha H s t i hH (x, k))).symm
          _ ≤ ENNReal.ofReal (ell p H / tentEta p * n * logScale p.N^2) := by
              apply ENNReal.ofReal_le_ofReal
              have hp := mul_le_mul hAx.2.le (prefixLocalM_le a H s x i)
                (prefixLocalM_nonneg a H s x i) hLq0
              have hc := mul_le_mul_of_nonneg_left hp hcoef
              nlinarith [hc]
      · have hzero : ∀ k : Fin n, {z : ℝ × Fin n | z.1 ∈ Icc 0 (H*s) ∧ z.2 ≠ i ∧
            tent t (tentHeight p a H s t i) z.1 < logScale p.N^2}.indicator
              (fun z => ENNReal.ofReal (observationDensity p a H s t i z)) (x, k) = 0 := by
          intro k
          rw [indicator_of_notMem]
          intro hk
          exact hAx ⟨hk.1, hk.2.2⟩
        calc _ = 0 := Finset.sum_eq_zero (fun k _ => hzero k)
          _ ≤ _ := zero_le
    · have hz : ∀ k : Fin n, {z : ℝ × Fin n | z.1 ∈ Icc 0 (H*s) ∧ z.2 ≠ i ∧
          tent t (tentHeight p a H s t i) z.1 < logScale p.N^2}.indicator
            (fun z => ENNReal.ofReal (observationDensity p a H s t i z)) (x, k) = 0 := by
        intro k
        by_cases hk : (x, k) ∈ {z : ℝ × Fin n | z.1 ∈ Icc 0 (H*s) ∧ z.2 ≠ i ∧
            tent t (tentHeight p a H s t i) z.1 < logScale p.N^2}
        · rw [indicator_of_mem hk]
          have htent0 : tent t (tentHeight p a H s t i) x = 0 := by
            obtain ⟨-, -, hlt⟩ := hk
            by_contra hne
            have hpos : 0 < tent t (tentHeight p a H s t i) x :=
              lt_of_le_of_ne (le_max_left _ _) (Ne.symm hne)
            exact hx (norm_tent_small_mem t _ x _ hpos hlt)
          simp [observationDensity, htent0]
        · rw [indicator_of_notMem hk]
      rw [indicator_of_notMem hx]
      calc _ = 0 := Finset.sum_eq_zero (fun k _ => hz k)
        _ ≤ _ := zero_le
  unfold observations observationBase
  rw [withDensity_apply _ hAm, ← lintegral_indicator hAm, lintegral_prod _ hmeasInd.aemeasurable]
  simp only [lintegral_count, tsum_fintype]
  calc _ ≤ ∫⁻ x, (Icc (t - tentHeight p a H s t i) (t - tentHeight p a H s t i + logScale p.N^2)
          ∪ Icc (t + tentHeight p a H s t i - logScale p.N^2) (t + tentHeight p a H s t i)).indicator
          (fun _ => ENNReal.ofReal (ell p H / tentEta p * n * logScale p.N^2)) x :=
        lintegral_mono key
    _ = ENNReal.ofReal (ell p H / tentEta p * n * logScale p.N^2) * volume
          (Icc (t - tentHeight p a H s t i) (t - tentHeight p a H s t i + logScale p.N^2)
          ∪ Icc (t + tentHeight p a H s t i - logScale p.N^2) (t + tentHeight p a H s t i)) :=
        lintegral_indicator_const hIm _
    _ ≤ ENNReal.ofReal (ell p H / tentEta p * n * logScale p.N^2) * ENNReal.ofReal (2 * logScale p.N^2) :=
        by gcongr
    _ = ENNReal.ofReal (ell p H / tentEta p * n * logScale p.N^2 * (2 * logScale p.N^2)) := by
        rw [← ENNReal.ofReal_mul hX0]


theorem norm_meas_B {n : ℕ} {p : StressParams} {a : StressPaths n} (ha : StressData p a)
    (H s : ℝ) (hH : 0 < H) (hs : s ∈ Icc 0 p.T) (i : Fin n) :
    MeasurableSet {z : ℝ × Fin n | z.1 ∈ Icc 0 (H*s) ∧ z.2 ≠ i ∧ 1 < ‖scaledW a H z.1 i z.2‖} := by
  refine norm_meas_z (Icc 0 (H*s)) measurableSet_Icc i
    (fun u k => 1 < ‖scaledW a H u i k‖) (fun k => ?_)
  exact norm_meas_lt (g := fun u => ‖scaledW a H u i k‖) measurableSet_Icc
    (scaledW_continuousOn ha H s hH hs i k) 1

theorem norm_fast_pt {n : ℕ} {p : StressParams} {a : StressPaths n} (ha : StressData p a)
    (H s t : ℝ) (hH : 0 < H) (hs : s ∈ Icc 0 p.T) (i : Fin n) (U : ℝ) (E : Set ℝ)
    (hh0 : 0 ≤ tentHeight p a H s t i) (hhU : tentHeight p a H s t i < 2*U)
    (hsupp : ∀ x, 0 < tent t (tentHeight p a H s t i) x → x ∈ E) (hEI : E ⊆ Icc 0 (H*s)) (x : ℝ) :
    ∑ k : Fin n, {z : ℝ × Fin n | z.1 ∈ Icc 0 (H*s) ∧ z.2 ≠ i ∧
        1 < ‖scaledW a H z.1 i z.2‖}.indicator
          (fun z => ENNReal.ofReal (observationDensity p a H s t i z)) (x, k)
      ≤ E.indicator (fun x => ENNReal.ofReal (ell p H / tentEta p * (2*U) * fastObsM a H x i)) x := by
  have hcoef : 0 ≤ ell p H / tentEta p := div_nonneg (ell_pos ha H hH).le (tentEta_pos ha).le
  have htent_nn : 0 ≤ tent t (tentHeight p a H s t i) x := le_max_left _ _
  have htent_le : tent t (tentHeight p a H s t i) x ≤ 2*U := by
    unfold tent
    have h1 : tentHeight p a H s t i - |x - t| ≤ tentHeight p a H s t i := by
      linarith [abs_nonneg (x - t)]
    have h2 : max 0 (tentHeight p a H s t i - |x-t|) ≤ tentHeight p a H s t i := max_le hh0 h1
    linarith
  have hfast_nn : 0 ≤ fastObsM a H x i := by
    unfold fastObsM
    exact Finset.sum_nonneg (fun l _ => Real.rpow_nonneg (by linarith [scaledR_nonneg a H x i l]) _)
  by_cases hxI : x ∈ Icc 0 (H*s)
  · have hterm : ∀ k : Fin n, {z : ℝ × Fin n | z.1 ∈ Icc 0 (H*s) ∧ z.2 ≠ i ∧
        1 < ‖scaledW a H z.1 i z.2‖}.indicator
          (fun z => ENNReal.ofReal (observationDensity p a H s t i z)) (x, k)
        = ENNReal.ofReal (if k ≠ i ∧ 1 < ‖scaledW a H x i k‖ then
            ell p H / tentEta p * tent t (tentHeight p a H s t i) x *
              (1 + scaledR a H x i k)^(-3:ℝ) else 0) := by
      intro k
      by_cases hk : k ≠ i ∧ 1 < ‖scaledW a H x i k‖
      · rw [if_pos hk, indicator_of_mem (show (x, k) ∈ {z : ℝ × Fin n | z.1 ∈ Icc 0 (H*s) ∧ z.2 ≠ i ∧
            1 < ‖scaledW a H z.1 i z.2‖} from ⟨hxI, hk.1, hk.2⟩)]
        simp [observationDensity, hxI, hk.1]
      · rw [if_neg hk, indicator_of_notMem (by rintro ⟨-, h1, h2⟩; exact hk ⟨h1, h2⟩),
          ENNReal.ofReal_zero]
    have hnn : ∀ k : Fin n, 0 ≤ (if k ≠ i ∧ 1 < ‖scaledW a H x i k‖ then
            ell p H / tentEta p * tent t (tentHeight p a H s t i) x *
              (1 + scaledR a H x i k)^(-3:ℝ) else 0) := by
      intro k
      split_ifs
      · exact mul_nonneg (mul_nonneg hcoef htent_nn)
          (Real.rpow_nonneg (by linarith [scaledR_nonneg a H x i k]) _)
      · exact le_rfl
    have hsum : ∑ k : Fin n, (if k ≠ i ∧ 1 < ‖scaledW a H x i k‖ then
            ell p H / tentEta p * tent t (tentHeight p a H s t i) x *
              (1 + scaledR a H x i k)^(-3:ℝ) else 0)
        = ell p H / tentEta p * tent t (tentHeight p a H s t i) x * fastObsM a H x i := by
      unfold fastObsM
      rw [Finset.mul_sum, Finset.sum_filter]
    rw [Finset.sum_congr rfl (fun k _ => hterm k), ← ENNReal.ofReal_sum_of_nonneg (fun k _ => hnn k),
      hsum]
    by_cases hxE : x ∈ E
    · rw [indicator_of_mem hxE]
      apply ENNReal.ofReal_le_ofReal
      have h1 : tent t (tentHeight p a H s t i) x * fastObsM a H x i ≤ 2*U * fastObsM a H x i :=
        mul_le_mul_of_nonneg_right htent_le hfast_nn
      have h2 := mul_le_mul_of_nonneg_left h1 hcoef
      calc _ = ell p H / tentEta p * (tent t (tentHeight p a H s t i) x * fastObsM a H x i) := by ring
        _ ≤ ell p H / tentEta p * (2*U * fastObsM a H x i) := h2
        _ = _ := by ring
    · rw [indicator_of_notMem hxE]
      have htent0 : tent t (tentHeight p a H s t i) x = 0 := by
        by_contra hne
        exact hxE (hsupp x (lt_of_le_of_ne htent_nn (Ne.symm hne)))
      rw [htent0]
      simp
  · have hz : ∀ k : Fin n, {z : ℝ × Fin n | z.1 ∈ Icc 0 (H*s) ∧ z.2 ≠ i ∧
        1 < ‖scaledW a H z.1 i z.2‖}.indicator
          (fun z => ENNReal.ofReal (observationDensity p a H s t i z)) (x, k) = 0 := by
      intro k
      rw [indicator_of_notMem (by rintro ⟨h1, -⟩; exact hxI h1)]
    calc _ = 0 := Finset.sum_eq_zero (fun k _ => hz k)
      _ ≤ _ := zero_le


theorem norm_fast_bound {n : ℕ} {p : StressParams} {a : StressPaths n} (ha : StressData p a)
    (H s t : ℝ) (hH : 0 < H) (hs : s ∈ Icc 0 p.T) (i : Fin n) (U : ℝ) (E : Set ℝ)
    (hE : MeasurableSet E)
    (hh0 : 0 ≤ tentHeight p a H s t i) (hhU : tentHeight p a H s t i < 2*U)
    (hsupp : ∀ x, 0 < tent t (tentHeight p a H s t i) x → x ∈ E) (hEI : E ⊆ Icc 0 (H*s))
    (hint : IntegrableOn (fun u => fastObsM a H u i) E) :
    observations p a H s t i {z : ℝ × Fin n | z.1 ∈ Icc 0 (H*s) ∧ z.2 ≠ i ∧
      1 < ‖scaledW a H z.1 i z.2‖} ≤
    ENNReal.ofReal (ell p H / tentEta p * (2*U) * ∫ u in E, fastObsM a H u i) := by
  have hmeasB := norm_meas_B ha H s hH hs i
  have hmeasF : Measurable (fun z => ENNReal.ofReal (observationDensity p a H s t i z)) := by
    apply Measurable.ennreal_ofReal
    apply measurable_from_prod_countable_left
    intro k
    exact observationDensity_section_measurable p a ha H s t hH hs i k
  have hmeasInd := hmeasF.indicator hmeasB
  have hcoef : 0 ≤ ell p H / tentEta p * (2*U) := by
    apply mul_nonneg (div_nonneg (ell_pos ha H hH).le (tentEta_pos ha).le)
    linarith
  have hfast_nn : ∀ x, 0 ≤ fastObsM a H x i := fun x => by
    unfold fastObsM
    exact Finset.sum_nonneg (fun l _ => Real.rpow_nonneg (by linarith [scaledR_nonneg a H x i l]) _)
  unfold observations observationBase
  rw [withDensity_apply _ hmeasB, ← lintegral_indicator hmeasB,
    lintegral_prod _ hmeasInd.aemeasurable]
  simp only [lintegral_count, tsum_fintype]
  calc _ ≤ ∫⁻ x, E.indicator (fun x => ENNReal.ofReal (ell p H / tentEta p * (2*U) *
          fastObsM a H x i)) x :=
        lintegral_mono (fun x => norm_fast_pt ha H s t hH hs i U E hh0 hhU hsupp hEI x)
    _ = ∫⁻ x in E, ENNReal.ofReal (ell p H / tentEta p * (2*U) * fastObsM a H x i) :=
        lintegral_indicator hE _
    _ = ENNReal.ofReal (∫ x in E, ell p H / tentEta p * (2*U) * fastObsM a H x i) :=
        (ofReal_integral_eq_lintegral_ofReal (hint.const_mul _)
          (ae_of_all _ (fun x => mul_nonneg hcoef (hfast_nn x)))).symm
    _ = ENNReal.ofReal (ell p H / tentEta p * (2*U) * ∫ u in E, fastObsM a H u i) := by
        rw [integral_const_mul]


theorem norm_fast_integrable {n : ℕ} {p : StressParams} {a : StressPaths n} (ha : StressData p a)
    (H s : ℝ) (hH : 0 < H) (hs : s ∈ Icc 0 p.T) (i : Fin n) (E : Set ℝ)
    (hE : MeasurableSet E) (hEI : E ⊆ Icc 0 (H*s)) :
    IntegrableOn (fun u => fastObsM a H u i) E := by
  set term : Fin n → ℝ → ℝ := fun l u =>
    if (l ≠ i ∧ 1 < ‖scaledW a H u i l‖) then (1 + scaledR a H u i l)^(-3:ℝ) else 0 with hterm
  have hfun : (fun u => fastObsM a H u i) = fun u => ∑ l, term l u := by
    funext u
    unfold fastObsM
    rw [Finset.sum_filter]
  have hterm_aesm : ∀ l : Fin n, AEStronglyMeasurable (term l) (volume.restrict (Icc 0 (H*s))) := by
    intro l
    by_cases hl : l ≠ i
    · have hS : MeasurableSet {u : ℝ | u ∈ Icc 0 (H*s) ∧ 1 < ‖scaledW a H u i l‖} :=
        norm_meas_lt (g := fun u => ‖scaledW a H u i l‖) measurableSet_Icc
          (scaledW_continuousOn ha H s hH hs i l) 1
      have hg : ContinuousOn (fun u => (1 + scaledR a H u i l)^(-3:ℝ)) (Icc 0 (H*s)) := by
        have hc1 : ContinuousOn (fun u => 1 + scaledR a H u i l) (Icc 0 (H*s)) :=
          continuousOn_const.add (scaledR_continuousOn p a ha H s hH hs i l)
        exact hc1.rpow_const (fun u _ => Or.inl (ne_of_gt (by
          linarith [scaledR_nonneg a H u i l])))
      have hg' : AEStronglyMeasurable (fun u => (1 + scaledR a H u i l)^(-3:ℝ))
          (volume.restrict (Icc 0 (H*s))) := hg.aestronglyMeasurable measurableSet_Icc
      have hind := hg'.indicator hS
      refine hind.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
      by_cases h1 : 1 < ‖scaledW a H u i l‖
      · have hmem : u ∈ {u : ℝ | u ∈ Icc 0 (H*s) ∧ 1 < ‖scaledW a H u i l‖} := ⟨hu, h1⟩
        rw [indicator_of_mem hmem, hterm]
        simp only [hl, h1, ne_eq, not_false_eq_true, true_and, if_true]
      · have hnmem : u ∉ {u : ℝ | u ∈ Icc 0 (H*s) ∧ 1 < ‖scaledW a H u i l‖} :=
          fun hm => h1 hm.2
        rw [indicator_of_notMem hnmem, hterm]
        simp only [hl, h1, ne_eq, not_false_eq_true, true_and, if_false]
    · have hz : term l = fun _ => 0 := by
        funext u
        simp [hterm, hl]
      rw [hz]
      exact aestronglyMeasurable_const
  have hsum_aesm : AEStronglyMeasurable (fun u => ∑ l, term l u) (volume.restrict (Icc 0 (H*s))) := by
    have h := Finset.aestronglyMeasurable_sum (Finset.univ : Finset (Fin n)) (fun l _ => hterm_aesm l)
    convert h using 1
    funext u
    simp [Finset.sum_apply]
  have hfin : volume E ≠ ⊤ := (measure_mono hEI |>.trans_lt measure_Icc_lt_top).ne
  have hbd : ∀ u, ∑ l, term l u ≤ (n:ℝ) := by
    intro u
    have h1 : ∀ l, term l u ≤ 1 := by
      intro l
      simp only [hterm]
      split_ifs with hc
      · exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [scaledR_nonneg a H u i l])
          (by norm_num)
      · norm_num
    calc ∑ l, term l u ≤ ∑ _l : Fin n, (1:ℝ) := Finset.sum_le_sum (fun l _ => h1 l)
      _ = (n:ℝ) := by simp
  have hnn : ∀ u, 0 ≤ ∑ l, term l u := by
    intro u
    apply Finset.sum_nonneg
    intro l _
    simp only [hterm]
    split_ifs
    · exact Real.rpow_nonneg (by linarith [scaledR_nonneg a H u i l]) _
    · exact le_rfl
  rw [hfun]
  refine Integrable.mono' (integrableOn_const hfin (C := (n:ℝ))) ?_ ?_
  · exact (hsum_aesm.mono_measure (Measure.restrict_mono hEI le_rfl))
  · filter_upwards [ae_restrict_mem hE] with u _
    rw [Real.norm_of_nonneg (hnn u)]
    exact hbd u


theorem norm_meas_C {n : ℕ} {p : StressParams} {a : StressPaths n} (ha : StressData p a)
    (H s : ℝ) (hH : 0 < H) (hs : s ∈ Icc 0 p.T) (i : Fin n) (rad : ℝ) :
    MeasurableSet {z : ℝ × Fin n | z.1 ∈ Icc 0 (H*s) ∧ z.2 ≠ i ∧ scaledR a H z.1 i z.2 ≤ rad} := by
  refine norm_meas_z (Icc 0 (H*s)) measurableSet_Icc i
    (fun u k => scaledR a H u i k ≤ rad) (fun k => ?_)
  exact norm_meas_le (g := fun u => scaledR a H u i k) measurableSet_Icc
    (scaledR_continuousOn p a ha H s hH hs i k) rad

theorem norm_height_lt (h : ℝ) (hh : 0 ≤ h) : h < 2 * heightUnit (heightIndex h) := by
  rcases eq_or_lt_of_le hh with h0 | hpos
  · have hU : 0 < heightUnit (heightIndex h) := by unfold heightUnit; positivity
    linarith
  · have h1 := Int.lt_floor_add_one (Real.log h / Real.log 2)
    have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    unfold heightIndex at *
    rw [div_lt_iff₀ hl2] at h1
    have hlt : Real.log h < ((Int.floor (Real.log h / Real.log 2) : ℝ) + 1) * Real.log 2 := by
      linarith
    have hpow : h < (2:ℝ)^(Int.floor (Real.log h / Real.log 2) + 1) := by
      rw [← Real.log_lt_log_iff hpos (zpow_pos two_pos _), Real.log_zpow]
      push_cast
      linarith
    unfold heightUnit
    rw [zpow_add_one₀ two_ne_zero] at hpow
    linarith

theorem norm_cell_bounds (U t : ℝ) (hU : 0 < U) :
    ((longCellIndex U t : ℤ) : ℝ) * cellLength U ≤ t ∧
      t < (((longCellIndex U t : ℤ) : ℝ) + 1) * cellLength U := by
  have hL : 0 < cellLength U := by
    unfold cellLength longTheta
    positivity
  unfold longCellIndex
  have h1 := Int.floor_le (t / cellLength U)
  have h2 := Int.lt_floor_add_one (t / cellLength U)
  exact ⟨(le_div_iff₀ hL).1 h1, (div_lt_iff₀ hL).1 h2⟩


theorem norm_decomp {n : ℕ} {p : StressParams} {a : StressPaths n} (ha : StressData p a)
    (H s t c : ℝ) (hH : 0 < H) (hs : s ∈ Icc 0 p.T) (i : Fin n) :
    observations p a H s t i univ ≤
      observations p a H s t i (observationFilter p a H s t c i) +
      observations p a H s t i {z : ℝ × Fin n | z.1 ∈ Icc 0 (H*s) ∧ z.2 ≠ i ∧
        tent t (tentHeight p a H s t i) z.1 < logScale p.N^2} +
      observations p a H s t i {z : ℝ × Fin n | z.1 ∈ Icc 0 (H*s) ∧ z.2 ≠ i ∧
        1 < ‖scaledW a H z.1 i z.2‖} +
      observations p a H s t i {z : ℝ × Fin n | z.1 ∈ Icc 0 (H*s) ∧ z.2 ≠ i ∧
        scaledR a H z.1 i z.2 ≤ observationRadius p c} := by
  have hint : ∀ S : Set (ℝ × Fin n), MeasurableSet S →
      observations p a H s t i S = ∫⁻ z, S.indicator
        (fun z => ENNReal.ofReal (observationDensity p a H s t i z)) z ∂(observationBase n) := by
    intro S hS
    unfold observations
    rw [withDensity_apply _ hS, lintegral_indicator hS]
  have hmeasF : Measurable (fun z => ENNReal.ofReal (observationDensity p a H s t i z)) := by
    apply Measurable.ennreal_ofReal
    apply measurable_from_prod_countable_left
    intro k
    exact observationDensity_section_measurable p a ha H s t hH hs i k
  have hFm := norm_meas_filter ha H s t c hH hs i
  have hAm := norm_meas_tentSmall ha H s t hH hs i
  have hBm := norm_meas_B ha H s hH hs i
  have hCm := norm_meas_C ha H s hH hs i (observationRadius p c)
  rw [hint univ MeasurableSet.univ, hint _ hFm, hint _ hAm, hint _ hBm, hint _ hCm,
    Set.indicator_univ]
  set f := (fun z : ℝ × Fin n => ENNReal.ofReal (observationDensity p a H s t i z)) with hf
  have hpt : ∀ z : ℝ × Fin n, f z ≤
      (observationFilter p a H s t c i).indicator f z +
      {z : ℝ × Fin n | z.1 ∈ Icc 0 (H*s) ∧ z.2 ≠ i ∧
        tent t (tentHeight p a H s t i) z.1 < logScale p.N^2}.indicator f z +
      {z : ℝ × Fin n | z.1 ∈ Icc 0 (H*s) ∧ z.2 ≠ i ∧
        1 < ‖scaledW a H z.1 i z.2‖}.indicator f z +
      {z : ℝ × Fin n | z.1 ∈ Icc 0 (H*s) ∧ z.2 ≠ i ∧
        scaledR a H z.1 i z.2 ≤ observationRadius p c}.indicator f z := by
    intro z
    by_cases hz : z.1 ∈ Icc 0 (H*s) ∧ z.2 ≠ i
    · by_cases hA' : tent t (tentHeight p a H s t i) z.1 < logScale p.N^2
      · have hzA : z ∈ {z : ℝ × Fin n | z.1 ∈ Icc 0 (H*s) ∧ z.2 ≠ i ∧
            tent t (tentHeight p a H s t i) z.1 < logScale p.N^2} := ⟨hz.1, hz.2, hA'⟩
        rw [indicator_of_mem hzA]
        exact le_trans (le_add_left le_rfl) (le_trans le_self_add le_self_add)
      · by_cases hB' : 1 < ‖scaledW a H z.1 i z.2‖
        · have hzB : z ∈ {z : ℝ × Fin n | z.1 ∈ Icc 0 (H*s) ∧ z.2 ≠ i ∧
              1 < ‖scaledW a H z.1 i z.2‖} := ⟨hz.1, hz.2, hB'⟩
          rw [indicator_of_mem hzB]
          exact le_trans (le_add_left le_rfl) le_self_add
        · by_cases hC' : scaledR a H z.1 i z.2 ≤ observationRadius p c
          · have hzC : z ∈ {z : ℝ × Fin n | z.1 ∈ Icc 0 (H*s) ∧ z.2 ≠ i ∧
                scaledR a H z.1 i z.2 ≤ observationRadius p c} := ⟨hz.1, hz.2, hC'⟩
            rw [indicator_of_mem hzC]
            exact le_add_left le_rfl
          · have hzF : z ∈ observationFilter p a H s t c i := by
              refine ⟨hz.1, hz.2, ?_, ?_, ?_⟩
              · exact not_lt.1 hA'
              · exact not_lt.1 hB'
              · exact not_le.1 hC'
            rw [indicator_of_mem hzF]
            exact le_trans le_self_add (le_trans le_self_add le_self_add)
    · have hf0 : f z = 0 := by
        simp only [hf, observationDensity, if_neg hz, ENNReal.ofReal_zero]
      rw [hf0]
      exact zero_le
  have m1 : Measurable (fun z : ℝ × Fin n => (observationFilter p a H s t c i).indicator f z +
      {z : ℝ × Fin n | z.1 ∈ Icc 0 (H*s) ∧ z.2 ≠ i ∧
        tent t (tentHeight p a H s t i) z.1 < logScale p.N^2}.indicator f z +
      {z : ℝ × Fin n | z.1 ∈ Icc 0 (H*s) ∧ z.2 ≠ i ∧
        1 < ‖scaledW a H z.1 i z.2‖}.indicator f z) :=
    ((hmeasF.indicator hFm).add (hmeasF.indicator hAm)).add (hmeasF.indicator hBm)
  have m2 : Measurable (fun z : ℝ × Fin n => (observationFilter p a H s t c i).indicator f z +
      {z : ℝ × Fin n | z.1 ∈ Icc 0 (H*s) ∧ z.2 ≠ i ∧
        tent t (tentHeight p a H s t i) z.1 < logScale p.N^2}.indicator f z) :=
    (hmeasF.indicator hFm).add (hmeasF.indicator hAm)
  calc ∫⁻ z, f z ∂(observationBase n)
      ≤ ∫⁻ z, ((observationFilter p a H s t c i).indicator f z +
        {z : ℝ × Fin n | z.1 ∈ Icc 0 (H*s) ∧ z.2 ≠ i ∧
          tent t (tentHeight p a H s t i) z.1 < logScale p.N^2}.indicator f z +
        {z : ℝ × Fin n | z.1 ∈ Icc 0 (H*s) ∧ z.2 ≠ i ∧
          1 < ‖scaledW a H z.1 i z.2‖}.indicator f z +
        {z : ℝ × Fin n | z.1 ∈ Icc 0 (H*s) ∧ z.2 ≠ i ∧
          scaledR a H z.1 i z.2 ≤ observationRadius p c}.indicator f z) ∂(observationBase n) :=
        lintegral_mono hpt
    _ = ∫⁻ z, (observationFilter p a H s t c i).indicator f z + {z : ℝ × Fin n | z.1 ∈ Icc 0 (H*s) ∧ z.2 ≠ i ∧
          tent t (tentHeight p a H s t i) z.1 < logScale p.N^2}.indicator f z + {z : ℝ × Fin n | z.1 ∈ Icc 0 (H*s) ∧ z.2 ≠ i ∧
          1 < ‖scaledW a H z.1 i z.2‖}.indicator f z ∂(observationBase n) +
        ∫⁻ z, {z : ℝ × Fin n | z.1 ∈ Icc 0 (H*s) ∧ z.2 ≠ i ∧
          scaledR a H z.1 i z.2 ≤ observationRadius p c}.indicator f z ∂(observationBase n) :=
        lintegral_add_left m1 _
    _ = _ := by
        rw [lintegral_add_left m2, lintegral_add_left (hmeasF.indicator hFm)]

theorem norm_N0 (Δ κ : ℝ) (hΔ : 0 < Δ) (hκ : 0 < κ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      2 * ((N:ℝ)^Δ)⁻¹ * (Real.log (2*N))^(12:ℝ) ≤ κ := by
  set ε : ℝ := κ / (2 * 2^Δ) with hε
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hlit := (isLittleO_log_rpow_rpow_atTop (12:ℝ) hΔ).def hε0
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.1 hlit
  refine ⟨⌈X⌉₊ + 1, fun N hN => ?_⟩
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hNX : X ≤ 2 * (N:ℝ) := by
    have h1 : X ≤ (N:ℝ) := (Nat.le_ceil X).trans (by exact_mod_cast (by omega : ⌈X⌉₊ ≤ N))
    linarith
  have hbd := hX (2 * (N:ℝ)) hNX
  have h2N : (1:ℝ) ≤ 2 * N := by linarith
  have hL0 : 0 ≤ Real.log (2*N) := Real.log_nonneg h2N
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hL0 _),
    Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hbd
  have hN0 : (0:ℝ) < (N:ℝ)^Δ := Real.rpow_pos_of_pos (by linarith) Δ
  have hmul : (2*(N:ℝ))^Δ = 2^Δ * (N:ℝ)^Δ := Real.mul_rpow (by norm_num) (by linarith)
  have h2Δ : (0:ℝ) < 2^Δ := Real.rpow_pos_of_pos (by norm_num) Δ
  calc 2 * ((N:ℝ)^Δ)⁻¹ * (Real.log (2*N))^(12:ℝ)
      ≤ 2 * ((N:ℝ)^Δ)⁻¹ * (ε * (2*(N:ℝ))^Δ) :=
        mul_le_mul_of_nonneg_left hbd (by positivity)
    _ = 2 * ε * 2^Δ := by rw [hmul]; field_simp
    _ = κ := by rw [hε]; field_simp


theorem norm_supp (t h U : ℝ) (hU : 0 < U) (hh0 : 0 ≤ h) (hhU : h < 2*U) (x : ℝ)
    (hx : 0 < tent t h x) : x ∈ longCellExtended U (longCellIndex U t) := by
  obtain ⟨hc1, hc2⟩ := norm_cell_bounds U t hU
  unfold tent at hx
  have hpos : 0 < h - |x - t| := by
    by_contra hc
    push_neg at hc
    have : max 0 (h - |x - t|) = 0 := max_eq_left hc
    linarith
  have habs : |x - t| < h := by linarith
  obtain ⟨hl, hr⟩ := abs_lt.1 habs
  unfold longCellExtended
  constructor
  · linarith
  · linarith

theorem norm_tent_budget {n : ℕ} (p : StressParams) (H : ℝ) (hH1 : 1 ≤ H) (hlam : 0 < p.lam)
    (hk : n ≤ p.k) (hkl : (p.k:ℝ) * p.lam ≤ (p.N:ℝ)^(-p.delta)) (hN : 1 ≤ p.N)
    (hbig : 2 * ((p.N:ℝ)^p.delta)⁻¹ * (logScale p.N)^(12:ℝ) ≤ obsKappa) :
    ell p H / tentEta p * n * logScale p.N^2 * (2 * logScale p.N^2) ≤ obsKappa := by
  have hN' : (1:ℝ) ≤ (p.N:ℝ) := by exact_mod_cast hN
  have hL0 : 0 < logScale p.N := by
    unfold logScale
    apply Real.log_pos
    linarith
  have hη : tentEta p = (logScale p.N ^ (8:ℝ))⁻¹ := by
    unfold tentEta
    rw [Real.rpow_neg hL0.le]
  have hell0 : 0 ≤ ell p H := div_nonneg hlam.le (by positivity)
  have hH2 : 1 ≤ H^2 := by nlinarith
  have hellle : ell p H ≤ p.lam := by
    unfold ell
    exact div_le_self hlam.le hH2
  have hkn : (n:ℝ) ≤ p.k := by exact_mod_cast hk
  have hk0 : (0:ℝ) ≤ p.k := by positivity
  have hnell : (n:ℝ) * ell p H ≤ ((p.N:ℝ)^p.delta)⁻¹ := by
    calc (n:ℝ) * ell p H ≤ (p.k:ℝ) * ell p H := mul_le_mul_of_nonneg_right hkn hell0
      _ ≤ (p.k:ℝ) * p.lam := mul_le_mul_of_nonneg_left hellle hk0
      _ ≤ (p.N:ℝ)^(-p.delta) := hkl
      _ = ((p.N:ℝ)^p.delta)⁻¹ := Real.rpow_neg (by linarith) _
  have hL8 : logScale p.N ^ (8:ℝ) = logScale p.N ^ 8 := by
    rw [show (8:ℝ) = ((8:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  have hL12 : logScale p.N ^ (12:ℝ) = logScale p.N ^ 12 := by
    rw [show (12:ℝ) = ((12:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  rw [hη, div_inv_eq_mul, hL8]
  have key : ell p H * logScale p.N^8 * (n:ℝ) * logScale p.N^2 * (2*logScale p.N^2)
      = 2 * ((n:ℝ) * ell p H) * logScale p.N^(12:ℝ) := by
    rw [hL12]
    ring
  rw [key]
  calc 2 * ((n:ℝ) * ell p H) * logScale p.N^(12:ℝ)
      ≤ 2 * ((p.N:ℝ)^p.delta)⁻¹ * logScale p.N^(12:ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hnell (by norm_num))
          (Real.rpow_nonneg hL0.le _)
    _ ≤ obsKappa := hbig

/-- G6: normalization genuinely positive, by G3,G4,G5. -/
theorem observation_normalization (D Delta sigma B c : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2)
    (hB : 0 ≤ B) (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
    ∀ H s rho, speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 →
    ∀ (i j : Fin n) (e : ℝ × ℝ), i < j → retainedExcursion a H s rho i j e →
    longPassage p a H s i e → cleanLong p a H s i j e →
    ∀ t ∈ Icc e.1 e.2,
      observations p a H s t i {z | scaledR a H z.1 i z.2 ≤ observationRadius p c} ≤
        ENNReal.ofReal obsKappa →
      ENNReal.ofReal (5*obsKappa) ≤ observations p a H s t i (observationFilter p a H s t c i) ∧
      IsProbabilityMeasure (normalizedObservation p a H s t c i) ∧
      normalizedObservation p a H s t c i (observationFilter p a H s t c i)ᶜ=0 := by
  have hκ : 0 < obsKappa := by unfold obsKappa longTheta; norm_num
  obtain ⟨N₀, hN₀⟩ := norm_N0 Delta obsKappa hDelta hκ
  refine ⟨N₀ + 1, ?_⟩
  intro n p a hfix hN ha H s rho hH hs hrho i j e hij he hl hclean t ht hC
  have hHs := hH
  obtain ⟨j0, -, hH1, -⟩ := hH
  have hH0 : 0 < H := by linarith
  obtain ⟨-, hdel, -, -⟩ := hfix
  have hV := ha.valid
  unfold StressParams.Valid at hV
  obtain ⟨-, -, -, -, -, -, -, hlam0, -, -, hkl⟩ := hV
  have hN1 : 1 ≤ p.N := by omega
  have hbig : 2 * ((p.N:ℝ)^p.delta)⁻¹ * (logScale p.N)^(12:ℝ) ≤ obsKappa := by
    rw [hdel]
    exact hN₀ p.N (by omega)
  have hAk := le_trans (norm_tentSmall_bound ha H s t hH0 hs i)
    (ENNReal.ofReal_le_ofReal (norm_tent_budget p H hH1 hlam0 ha.count hkl hN1 hbig))
  have hh0 : 0 ≤ tentHeight p a H s t i :=
    le_trans (Real.sqrt_nonneg _) ((tent_height_facts p a ha H s hHs hs i).2 t).1
  have hcl := hclean.2 t ht
  obtain ⟨hEI, -, hfast⟩ := hcl
  have hU : 0 < heightUnit (heightIndex (tentHeight p a H s t i)) := by
    unfold heightUnit; positivity
  have hhU := norm_height_lt (tentHeight p a H s t i) hh0
  have hE : MeasurableSet (longCellExtended (heightUnit (heightIndex (tentHeight p a H s t i)))
      (longCellIndex (heightUnit (heightIndex (tentHeight p a H s t i))) t)) := by
    unfold longCellExtended
    exact measurableSet_Icc
  have hint := norm_fast_integrable ha H s hH0 hs i _ hE hEI
  have hBk : observations p a H s t i {z : ℝ × Fin n | z.1 ∈ Icc 0 (H*s) ∧ z.2 ≠ i ∧
      1 < ‖scaledW a H z.1 i z.2‖} ≤ ENNReal.ofReal obsKappa := by
    refine (norm_fast_bound ha H s t hH0 hs i
      (heightUnit (heightIndex (tentHeight p a H s t i)))
      (longCellExtended (heightUnit (heightIndex (tentHeight p a H s t i)))
        (longCellIndex (heightUnit (heightIndex (tentHeight p a H s t i))) t))
      hE hh0 hhU
      (fun x hx => norm_supp t _ _ hU hh0 hhU x hx) hEI hint).trans (ENNReal.ofReal_le_ofReal ?_)
    have e : ell p H / tentEta p * (2 * heightUnit (heightIndex (tentHeight p a H s t i))) *
        ∫ u in longCellExtended (heightUnit (heightIndex (tentHeight p a H s t i)))
          (longCellIndex (heightUnit (heightIndex (tentHeight p a H s t i))) t),
          fastObsM a H u i
        = 2 * ell p H * heightUnit (heightIndex (tentHeight p a H s t i)) / tentEta p *
        ∫ u in longCellExtended (heightUnit (heightIndex (tentHeight p a H s t i)))
          (longCellIndex (heightUnit (heightIndex (tentHeight p a H s t i))) t),
          fastObsM a H u i := by ring
    rw [e]
    exact hfast
  have hCk := (measure_mono (fun z (hz : z ∈ {z : ℝ × Fin n | z.1 ∈ Icc 0 (H*s) ∧ z.2 ≠ i ∧
      scaledR a H z.1 i z.2 ≤ observationRadius p c}) => hz.2.2)).trans hC
  have hdec := norm_decomp ha H s t c hH0 hs i
  have hM := observation_mass p a ha H s rho hHs hs hrho i j e hij he hl t ht
  have hκ3 : ENNReal.ofReal (3*obsKappa) = ENNReal.ofReal obsKappa + ENNReal.ofReal obsKappa
      + ENNReal.ofReal obsKappa := by
    rw [← ENNReal.ofReal_add hκ.le hκ.le, ← ENNReal.ofReal_add (by positivity) hκ.le]
    congr 1
    ring
  have h8 : ENNReal.ofReal (8*obsKappa) = ENNReal.ofReal (5*obsKappa) + ENNReal.ofReal (3*obsKappa) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  have hsum : ENNReal.ofReal (8*obsKappa) ≤
      observations p a H s t i (observationFilter p a H s t c i) + ENNReal.ofReal obsKappa
        + ENNReal.ofReal obsKappa + ENNReal.ofReal obsKappa := by
    calc ENNReal.ofReal (8*obsKappa) ≤ observations p a H s t i univ := hM.1
      _ ≤ _ := hdec
      _ ≤ _ := add_le_add (add_le_add (add_le_add le_rfl hAk) hBk) hCk
  have hF : ENNReal.ofReal (5*obsKappa) ≤ observations p a H s t i (observationFilter p a H s t c i) := by
    refine ENNReal.le_of_add_le_add_right (a := ENNReal.ofReal (3*obsKappa))
      ENNReal.ofReal_ne_top ?_
    calc ENNReal.ofReal (5*obsKappa) + ENNReal.ofReal (3*obsKappa)
        = ENNReal.ofReal (8*obsKappa) := h8.symm
      _ ≤ _ := hsum
      _ = _ := by rw [hκ3]; ring
  have hFm := norm_meas_filter ha H s t c hH0 hs i
  have hpos : observations p a H s t i (observationFilter p a H s t c i) ≠ 0 :=
    (lt_of_lt_of_le (ENNReal.ofReal_pos.2 (by linarith)) hF).ne'
  have hfin : observations p a H s t i (observationFilter p a H s t c i) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top
      (le_trans (measure_mono (subset_univ _)) hM.2)
  refine ⟨hF, ⟨?_⟩, ?_⟩
  · unfold normalizedObservation
    simp only [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply_univ]
    exact ENNReal.inv_mul_cancel hpos hfin
  · unfold normalizedObservation
    simp only [Measure.smul_apply, smul_eq_mul]
    rw [Measure.restrict_apply hFm.compl, compl_inter_self, measure_empty, mul_zero]

end RepulsiveChaos
