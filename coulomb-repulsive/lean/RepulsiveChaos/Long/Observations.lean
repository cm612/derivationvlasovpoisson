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
  exact hc.rpow_const (fun u _ => Or.inl (by linarith [scaledR_nonneg a H u i j]))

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

/-- G1: long complement obeys the fast duration test for any fixed c>0, eventually. -/
theorem long_or_fast (c : ℝ) (hc : 0 < c) :
    ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
      N₀ ≤ p.N → ∀ H s rho, speedScale p H → s ∈ Icc 0 p.T → rho ∈ Icc (1/2:ℝ) 1 →
      ∀ (i j : Fin n) (e : ℝ × ℝ), i < j → retainedExcursion a H s rho i j e →
        fastPassage p a H c i j e ∨ longPassage p a H s i e := by
  sorry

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

/-- G3: observation mass and incidence count at a fixed scale/cell. -/
theorem observation_mass {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s rho : ℝ) (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (hrho : rho ∈ Icc (1/2:ℝ) 1)
    (i j : Fin n) (e : ℝ × ℝ) (hij : i < j) (he : retainedExcursion a H s rho i j e)
    (hl : longPassage p a H s i e) (t : ℝ) (ht : t ∈ Icc e.1 e.2) :
    ENNReal.ofReal (8*obsKappa) ≤ observations p a H s t i univ ∧
      observations p a H s t i univ ≤ 1 := by
  sorry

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
  sorry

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
  sorry

end RepulsiveChaos
