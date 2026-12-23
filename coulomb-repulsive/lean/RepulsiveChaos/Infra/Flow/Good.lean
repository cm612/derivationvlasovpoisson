module

public import RepulsiveChaos.Infra.Flow.Tube
public import RepulsiveChaos.Setting.Law
public import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
public import Mathlib.Analysis.SpecificLimits.Basic

/-! F2: compatibility of nested regularizations and an entire collision-free solution
on a single conull measurable set. -/

@[expose] public section
namespace RepulsiveChaos

open CoulombCutoff MeasureTheory Set Filter Topology Metric
open scoped NNReal ENNReal

noncomputable def etaSequence (δ : ℝ) (N n : ℕ) : ℝ :=
  min (coreRadius δ N) 1 / (2 : ℝ) ^ (n+1)

def safeWindow {N : ℕ} (δ σ : ℝ) (m n : ℕ) (Z : Config N) : Prop :=
  ∀ t ∈ Icc (-(m : ℝ)) (m : ℝ), ∀ i j : Fin N, i ≠ j →
    etaSequence δ N n <
      ‖(regularFlow (coreRadius δ N) σ (etaSequence δ N n) t Z i).1 -
        (regularFlow (coreRadius δ N) σ (etaSequence δ N n) t Z j).1‖

theorem coreRadius_pos {N : ℕ} (hN : 1 ≤ N) (δ : ℝ) : 0 < coreRadius δ N := by
  unfold coreRadius; exact Real.rpow_pos_of_pos (by exact_mod_cast hN) _

theorem etaSequence_pos {N : ℕ} (hN : 1 ≤ N) (δ : ℝ) (n : ℕ) : 0 < etaSequence δ N n :=
  div_pos (lt_min (coreRadius_pos hN δ) zero_lt_one) (by positivity)

theorem etaSequence_le {N : ℕ} (hN : 1 ≤ N) (δ : ℝ) (n : ℕ) :
    etaSequence δ N n ≤ min (coreRadius δ N) 1 := by
  unfold etaSequence
  exact div_le_self (le_min (coreRadius_pos hN δ).le zero_le_one) (one_le_pow₀ (by norm_num))

theorem etaSequence_antitone {N : ℕ} (hN : 1 ≤ N) (δ : ℝ) : Antitone (etaSequence δ N) := by
  intro n n' hn
  unfold etaSequence
  apply div_le_div_of_nonneg_left (le_min (coreRadius_pos hN δ).le zero_le_one) (by positivity)
  exact pow_le_pow_right₀ (by norm_num) (Nat.succ_le_succ hn)

theorem etaSequence_tendsto_zero (δ : ℝ) (N : ℕ) : Tendsto (etaSequence δ N) atTop (𝓝 0) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1/2:ℝ) by norm_num) (by norm_num)).const_mul
    (min (coreRadius δ N) 1 / 2)
  convert h using 1
  · funext n
    unfold etaSequence
    rw [pow_succ,div_mul_eq_div_div,div_eq_mul_inv (a := (min (coreRadius δ N) 1)),one_div,inv_pow]
    ring
  · simp

/-- Agreement of the fields when all pair distances exceed the continuation radius. -/
theorem regular_field_eq {N : ℕ} {δ σ η : ℝ} (Z : Config N)
    (h : ∀ i j : Fin N, i ≠ j → η ≤ ‖(Z i).1 - (Z j).1‖) :
    CoulombCutoff.particleField (continuedForce (coreRadius δ N) σ η) Z = field δ σ Z := by
  funext i
  unfold field CoulombCutoff.particleField CoulombCutoff.particleForce
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  unfold continuedForce
  rw [if_neg (not_lt.mpr (h i j (Finset.mem_erase.mp hj).1.symm))]

/-- Uniqueness on the closed symmetric interval, including both endpoints. -/
theorem sol_eq_closed_window {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : NNReal} {F : E → E} (hL : LipschitzWith L F)
    {γ γ' : ℝ → E} {r : ℝ} (hr : 0 ≤ r)
    (hγ : IsSolOn (fun _ => F) γ (-r) r) (hγ' : IsSolOn (fun _ => F) γ' (-r) r)
    (hc : Continuous γ) (hc' : Continuous γ') (h0 : γ 0 = γ' 0) :
    ∀ t ∈ Icc (-r) r, γ t = γ' t := by
  intro t ht
  by_cases h : r = 0
  · subst r
    have ht' : t = 0 := by simpa using ht
    simpa [ht'] using h0
  · have hr' : 0 < r := lt_of_le_of_ne hr (Ne.symm h)
    have hγ1 : IsSolOn (fun _ => F) γ (0-r) (0+r) := by simpa using hγ
    have hγ2 : IsSolOn (fun _ => F) γ' (0-r) (0+r) := by simpa using hγ'
    have hsub : Ioo (-r) r ⊆ {s | γ s = γ' s} := by
      intro u hu
      exact IsSolOn.eq_of_lt (fun _ => hL) hγ1 hγ2 h0 (by simpa using abs_lt.mpr hu)
    have hcl : IsClosed {s | γ s = γ' s} := isClosed_eq hc hc'
    have hss := closure_minimal hsub hcl
    rw [closure_Ioo (by linarith : -r ≠ r)] at hss
    exact hss ht

/-- Finer continuations agree on any safe time window. -/
theorem safeWindow_agreement {N : ℕ} (hN : 1 ≤ N) {δ σ : ℝ}
    (hσ : 0 < σ) (hσ' : σ < 1) (m n n' : ℕ) (hn : n ≤ n') (Z : Config N)
    (hsafe : safeWindow δ σ m n Z) :
    safeWindow δ σ m n' Z ∧
    ∀ t ∈ Icc (-(m : ℝ)) (m : ℝ),
      regularFlow (coreRadius δ N) σ (etaSequence δ N n') t Z =
        regularFlow (coreRadius δ N) σ (etaSequence δ N n) t Z := by
  let ε := coreRadius δ N
  let η := etaSequence δ N n
  let η' := etaSequence δ N n'
  have hε : 0 < ε := coreRadius_pos hN δ
  have hη : 0 < η := etaSequence_pos hN δ n
  have hη' : 0 < η' := etaSequence_pos hN δ n'
  have hηε : η ≤ ε := (etaSequence_le hN δ n).trans (min_le_left _ _)
  have hη'ε : η' ≤ ε := (etaSequence_le hN δ n').trans (min_le_left _ _)
  have hηη' : η' ≤ η := etaSequence_antitone hN δ hn
  let γ := fun t => regularFlow ε σ η t Z
  let γ' := fun t => regularFlow ε σ η' t Z
  have hg := regularFlow_trajectory hε hσ hσ' hη hηε Z
  have hg' := regularFlow_trajectory hε hσ hσ' hη' hη'ε Z
  obtain ⟨L,hL⟩ := (continuedForce_bound hε hσ hσ' hη' hη'ε).1
  have hwin : IsSolOn (fun _ => CoulombCutoff.particleField (continuedForce ε σ η')) γ (-(m:ℝ)) m := by
    intro t ht
    have hD (i j : Fin N) (hij : i ≠ j) : η ≤ ‖(γ t i).1-(γ t j).1‖ :=
      (hsafe t ht i j hij).le
    have he := regular_field_eq (δ := δ) (σ := σ) (η := η) (γ t) hD
    have he' := regular_field_eq (δ := δ) (σ := σ) (η := η') (γ t) (fun i j hij => hηη'.trans (hD i j hij))
    change HasDerivWithinAt γ (CoulombCutoff.particleField (continuedForce (coreRadius δ N) σ η') (γ t)) _ t
    rw [he']
    exact ((he ▸ (hg.2 t)).hasDerivWithinAt)
  have hwin' : IsSolOn (fun _ => CoulombCutoff.particleField (continuedForce ε σ η')) γ' (-(m:ℝ)) m :=
    fun t _ => (hg'.2 t).hasDerivWithinAt
  have he := sol_eq_closed_window (regular_particleField_lip hL) (Nat.cast_nonneg m) hwin' hwin
    (continuous_iff_continuousAt.mpr fun t => (hg'.2 t).continuousAt) (continuous_iff_continuousAt.mpr fun t => (hg.2 t).continuousAt) (hg'.1.trans hg.1.symm)
  refine ⟨?_,he⟩
  intro t ht i j hij
  change η' < ‖(γ' t i).1-(γ' t j).1‖
  rw [he t ht]
  exact hηη'.trans_lt (hsafe t ht i j hij)

/-- Safe windows are Borel, by the measurable collision tube on every bounded box. -/
theorem safeWindow_measurable {N : ℕ} (hN : 1 ≤ N) {δ σ : ℝ}
    (hσ : 0 < σ) (hσ' : σ < 1) (m n : ℕ) :
    MeasurableSet {Z : Config N | safeWindow δ σ m n Z} := by
  have hε := coreRadius_pos hN δ
  have hη := etaSequence_pos hN δ n
  have hη' := etaSequence_le hN δ n
  have hset : {Z : Config N | safeWindow δ σ m n Z}ᶜ =
      ⋃ R : ℕ, collisionTube (coreRadius δ N) σ (etaSequence δ N n) R m := by
    ext Z
    simp only [mem_compl_iff, mem_setOf_eq,mem_iUnion]
    constructor
    · intro h
      obtain ⟨R,hR⟩ := exists_nat_ge ‖Z‖
      unfold safeWindow at h
      push_neg at h
      exact ⟨R, hR,h⟩
    · rintro ⟨R,hR,t,ht,i,j,hij,hbad⟩ h
      exact not_le_of_gt (h t ht i j hij) hbad
  apply MeasurableSet.of_compl
  rw [hset]
  apply MeasurableSet.iUnion
  intro R
  obtain ⟨C,hC,hbound⟩ := collisionTube_bound (N := N) hε hσ hσ' (Nat.cast_nonneg (α := ℝ) R) (Nat.cast_nonneg (α := ℝ) m)
  exact (hbound _ hη hη').1

/-- Borel–Cantelli on bounded boxes and then a countable spatial exhaustion. -/
theorem safeWindow_aeeventually {N : ℕ} (hN : 1 ≤ N) {δ σ : ℝ}
    (hσ : 0 < σ) (hσ' : σ < 1) (m : ℕ) :
    ∀ᵐ Z ∂(volume : Measure (Config N)), ∃ n₀ : ℕ, ∀ n ≥ n₀, safeWindow δ σ m n Z := by
  have hε := coreRadius_pos hN δ
  let S := fun R n : ℕ => collisionTube (N := N) (coreRadius δ N) σ (etaSequence δ N n) R m
  have hsum (R : ℕ) : (∑' n, volume (S R n)) ≠ ⊤ := by
    obtain ⟨C,hC,hbound⟩ := collisionTube_bound (N := N) hε hσ hσ' (Nat.cast_nonneg (α := ℝ) R) (Nat.cast_nonneg (α := ℝ) m)
    have hs : Summable (fun n : ℕ => C * (1/4:ℝ)^n) :=
      (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/4:ℝ)) (by norm_num)).mul_left C
    apply ne_top_of_le_ne_top hs.tsum_ofReal_ne_top
    apply ENNReal.tsum_le_tsum
    intro n
    refine ((hbound _ (etaSequence_pos hN δ n) (etaSequence_le hN δ n)).2).trans ?_
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ hC
    have hη : 0 ≤ etaSequence δ N n := (etaSequence_pos hN δ n).le
    have hηb : etaSequence δ N n ≤ (1/2:ℝ)^n := by
      unfold etaSequence
      have h : min (coreRadius δ N) 1 ≤ 2 := (min_le_right _ _).trans (by norm_num)
      rw [pow_succ]
      calc _ ≤ 2 / ((2:ℝ)^n * 2) := div_le_div_of_nonneg_right h (by positivity)
           _ = (1/2:ℝ)^n := by rw [div_pow]; field_simp; ring
    calc etaSequence δ N n ^ 2 ≤ ((1/2:ℝ)^n)^2 := pow_le_pow_left₀ hη hηb _
      _ = (1/4:ℝ)^n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hae : ∀ᵐ Z ∂(volume : Measure (Config N)), ∀ R : ℕ, ∀ᶠ n in atTop, Z ∉ S R n :=
    ae_all_iff.mpr fun R => ae_eventually_notMem (hsum R)
  filter_upwards [hae] with Z hZ
  obtain ⟨R,hR⟩ := exists_nat_ge ‖Z‖
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp (hZ R)
  refine ⟨n₀,fun n hn t ht i j hij => ?_⟩
  by_contra! h
  exact hn₀ n hn ⟨hR,t,ht,i,j,hij,h⟩

/-- Two safe approximants on possibly different windows agree on their overlap. -/
theorem safe_overlap {N : ℕ} (hN : 1 ≤ N) {δ σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1)
    (m n m' n' : ℕ) (Z : Config N) (h : safeWindow δ σ m n Z)
    (h' : safeWindow δ σ m' n' Z) (t : ℝ) (ht : t ∈ Icc (-(m:ℝ)) m) (ht' : t ∈ Icc (-(m':ℝ)) m') :
    regularFlow (coreRadius δ N) σ (etaSequence δ N n) t Z =
      regularFlow (coreRadius δ N) σ (etaSequence δ N n') t Z :=
  ((safeWindow_agreement hN hσ hσ' m n (max n n') (le_max_left _ _) Z h).2 t ht).symm.trans
    ((safeWindow_agreement hN hσ hσ' m' n' (max n n') (le_max_right _ _) Z h').2 t ht')

/-- Any entire collision-free trajectory coincides with sufficiently fine regularizations
on each fixed window (pointwise, with no probabilistic qualification). -/
theorem entire_regular_eventually {N : ℕ} (hN : 1 ≤ N) {δ σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1)
    {Z : Config N} {γ : ℝ → Config N} (hγ : IsEntireTrajectory δ σ Z γ) (m : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, safeWindow δ σ m n Z ∧
      ∀ t ∈ Icc (-(m:ℝ)) m, regularFlow (coreRadius δ N) σ (etaSequence δ N n) t Z = γ t := by
  have hc : Continuous γ := continuous_iff_continuousAt.mpr fun t => (hγ.2.2 t).continuousAt
  have he (i j : Fin N) : ∀ᶠ n in atTop, i ≠ j → ∀ t ∈ Icc (-(m:ℝ)) m,
      etaSequence δ N n < ‖(γ t i).1-(γ t j).1‖ := by
    by_cases hij : i = j
    · exact Eventually.of_forall fun n hh => (hh hij).elim
    · let r := fun t => ‖(γ t i).1-(γ t j).1‖
      have hr : Continuous r := by fun_prop
      obtain ⟨u,hu,hmin⟩ := isCompact_Icc.exists_isMinOn
        (show (Icc (-(m:ℝ)) (m:ℝ)).Nonempty from ⟨0,by exact ⟨neg_nonpos.mpr (Nat.cast_nonneg m),Nat.cast_nonneg m⟩⟩) hr.continuousOn
      have hr0 : 0 < r u := norm_pos_iff.mpr (sub_ne_zero.mpr (hγ.2.1 u i j hij))
      have ht : ∀ᶠ n in atTop, etaSequence δ N n < r u := (etaSequence_tendsto_zero δ N).eventually_lt_const hr0
      exact ht.mono fun n hn _ t ht => hn.trans_le (hmin ht)
  have hall : ∀ᶠ n in atTop, ∀ i j : Fin N, i ≠ j → ∀ t ∈ Icc (-(m:ℝ)) m,
      etaSequence δ N n < ‖(γ t i).1-(γ t j).1‖ :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => he i j
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp hall
  refine ⟨n₀,fun n hn => ?_⟩
  let ε := coreRadius δ N
  let η := etaSequence δ N n
  have hε := coreRadius_pos hN δ
  have hη := etaSequence_pos hN δ n
  have hηε := (etaSequence_le hN δ n).trans (min_le_left _ _)
  let γ' := fun t => regularFlow ε σ η t Z
  have hg' := regularFlow_trajectory hε hσ hσ' hη hηε Z
  obtain ⟨L,hL⟩ := (continuedForce_bound hε hσ hσ' hη hηε).1
  have hwin : IsSolOn (fun _ => CoulombCutoff.particleField (continuedForce ε σ η)) γ (-(m:ℝ)) m := by
    intro t ht
    change HasDerivWithinAt γ (CoulombCutoff.particleField (continuedForce ε σ η) (γ t)) _ t
    rw [regular_field_eq (δ := δ) (σ := σ) (η := η) (γ t) (fun i j hij => (hn₀ n hn i j hij t ht).le)]
    exact (hγ.2.2 t).hasDerivWithinAt
  have hwin' : IsSolOn (fun _ => CoulombCutoff.particleField (continuedForce ε σ η)) γ' (-(m:ℝ)) m :=
    fun t _ => (hg'.2 t).hasDerivWithinAt
  have hEq := sol_eq_closed_window (regular_particleField_lip hL) (Nat.cast_nonneg m) hwin' hwin
    (continuous_iff_continuousAt.mpr fun t => (hg'.2 t).continuousAt) hc (hg'.1.trans hγ.1.symm)
  refine ⟨fun t ht i j hij => ?_,hEq⟩
  change η < ‖(γ' t i).1-(γ' t j).1‖
  rw [hEq t ht]
  exact hn₀ n hn i j hij t ht


/-- Construct the entire path by consistent safe-window patches. -/
theorem entire_of_safe {N : ℕ} (hN : 1 ≤ N) {δ σ : ℝ} (hσ : 0 < σ) (hσ' : σ < 1)
    (Z : Config N) (h : ∀ m : ℕ, ∃ n : ℕ, safeWindow δ σ m n Z) :
    ∃ γ, IsEntireTrajectory δ σ Z γ := by
  classical
  choose n hn using h
  let m := fun t : ℝ => Nat.ceil |t| + 1
  have hm (t : ℝ) : |t| < (m t : ℝ) := by
    dsimp [m]; push_cast; linarith [Nat.le_ceil |t|]
  have ht (t : ℝ) : t ∈ Icc (-(m t : ℝ)) (m t : ℝ) := abs_le.mp (hm t).le
  let γ := fun t : ℝ => regularFlow (coreRadius δ N) σ (etaSequence δ N (n (m t))) t Z
  have hagree : ∀ (k : ℕ) (t : ℝ), t ∈ Icc (-(k:ℝ)) k →
      γ t = regularFlow (coreRadius δ N) σ (etaSequence δ N (n k)) t Z :=
    fun k t htk => safe_overlap hN hσ hσ' (m t) (n (m t)) k (n k) Z (hn (m t)) (hn k) t (ht t) htk
  have hzero : γ 0 = Z := (regularFlow_trajectory (coreRadius_pos hN δ) hσ hσ'
    (etaSequence_pos hN δ _) ((etaSequence_le hN δ _).trans (min_le_left _ _)) Z).1
  have hsep : ∀ t, DistinctPositions (γ t) := by
    intro t i j hij he
    have hh := hn (m t) t (ht t) i j hij
    change etaSequence δ N (n (m t)) < ‖(γ t i).1-(γ t j).1‖ at hh
    rw [he,sub_self,norm_zero] at hh
    exact (not_lt_of_ge (etaSequence_pos hN δ _).le) hh
  refine ⟨γ,hzero,hsep,?_⟩
  intro t
  let k := m t
  let γk := fun s => regularFlow (coreRadius δ N) σ (etaSequence δ N (n k)) s Z
  have hk : t ∈ Ioo (-(k:ℝ)) (k:ℝ) := abs_lt.mp (hm t)
  have hloc : γ =ᶠ[𝓝 t] γk := by
    filter_upwards [Ioo_mem_nhds hk.1 hk.2] with u hu
    exact hagree k u ⟨hu.1.le,hu.2.le⟩
  have hder := (regularFlow_trajectory (coreRadius_pos hN δ) hσ hσ'
    (etaSequence_pos hN δ (n k)) ((etaSequence_le hN δ (n k)).trans (min_le_left _ _)) Z).2 t
  have hfield := regular_field_eq (δ := δ) (σ := σ) (η := etaSequence δ N (n k)) (γk t)
    (fun i j hij => (hn k t ⟨hk.1.le,hk.2.le⟩ i j hij).le)
  change HasDerivAt γk (CoulombCutoff.particleField (continuedForce (coreRadius δ N) σ (etaSequence δ N (n k))) (γk t)) t at hder
  rw [hfield,← hloc.self_of_nhds] at hder
  exact hder.congr_of_eventuallyEq hloc

/-- Exact characterization, Borel measurability, conullness and uniqueness of the entire trajectory. -/
theorem goodInitial_characterize {N : ℕ} (hN : 1 ≤ N) {δ σ : ℝ}
    (hσ : 0 < σ) (hσ' : σ < 1) :
    (∀ Z : Config N, Z ∈ goodInitial δ σ ↔ ∀ m : ℕ, ∃ n : ℕ, safeWindow δ σ m n Z) ∧
    MeasurableSet (goodInitial (N := N) δ σ) ∧
    volume ((goodInitial (N := N) δ σ)ᶜ) = 0 ∧
    (∀ Z : Config N, Z ∈ goodInitial δ σ → ∃! γ, IsEntireTrajectory δ σ Z γ) := by
  have he : ∀ Z : Config N, Z ∈ goodInitial δ σ ↔ ∀ m : ℕ, ∃ n : ℕ, safeWindow δ σ m n Z := by
    intro Z
    constructor
    · rintro ⟨γ,hγ⟩ m
      obtain ⟨n,hn⟩ := entire_regular_eventually hN hσ hσ' hγ m
      exact ⟨n,(hn n le_rfl).1⟩
    · intro h
      exact entire_of_safe hN hσ hσ' Z h
  refine ⟨he,?_,?_,?_⟩
  · have hs : goodInitial (N := N) δ σ = ⋂ m : ℕ, ⋃ n : ℕ, {Z | safeWindow δ σ m n Z} := by
      ext Z; simp [he]
    rw [hs]
    exact MeasurableSet.iInter fun m => MeasurableSet.iUnion fun n => safeWindow_measurable hN hσ hσ' m n
  · have hae : ∀ᵐ Z ∂(volume : Measure (Config N)), ∀ m : ℕ, ∃ n₀ : ℕ, ∀ n ≥ n₀, safeWindow δ σ m n Z :=
      ae_all_iff.mpr (safeWindow_aeeventually hN hσ hσ')
    have hgood : ∀ᵐ Z ∂(volume : Measure (Config N)), Z ∈ goodInitial δ σ := by
      filter_upwards [hae] with Z hZ
      apply (he Z).mpr
      intro m
      obtain ⟨n,hn⟩ := hZ m
      exact ⟨n,hn n le_rfl⟩
    exact (ae_iff.mp hgood)
  · intro Z hZ
    obtain ⟨γ,hγ⟩ := hZ
    refine ⟨γ,hγ,fun γ' hγ' => ?_⟩
    funext t
    obtain ⟨m,hm⟩ := exists_nat_ge |t|
    have ht : t ∈ Icc (-(m:ℝ)) m := abs_le.mp hm
    obtain ⟨n,hn⟩ := entire_regular_eventually hN hσ hσ' hγ m
    obtain ⟨n',hn'⟩ := entire_regular_eventually hN hσ hσ' hγ' m
    exact ((hn' (max n n') (le_max_right _ _)).2 t ht).symm.trans
      ((hn (max n n') (le_max_left _ _)).2 t ht)

/-- The chosen entire flow agrees eventually with finite continuations on each window. -/
theorem particleFlow_eventually {N : ℕ} (hN : 1 ≤ N) {δ σ : ℝ}
    (hσ : 0 < σ) (hσ' : σ < 1) (m : ℕ) :
    ∀ᵐ Z ∂(volume : Measure (Config N)),
      ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ t ∈ Icc (-(m:ℝ)) m,
        regularFlow (coreRadius δ N) σ (etaSequence δ N n) t Z = particleFlow δ σ t Z := by
  have hae : ∀ᵐ Z ∂(volume : Measure (Config N)), Z ∈ goodInitial δ σ :=
    ae_iff.mpr (goodInitial_characterize hN hσ hσ').2.2.1
  filter_upwards [hae] with Z hZ
  have hγ : IsEntireTrajectory δ σ Z (Classical.choose hZ) := Classical.choose_spec hZ
  obtain ⟨n,hn⟩ := entire_regular_eventually hN hσ hσ' hγ m
  refine ⟨n,fun k hk t ht => ?_⟩
  unfold particleFlow
  rw [dif_pos hZ]
  exact (hn k hk).2 t ht


end RepulsiveChaos
