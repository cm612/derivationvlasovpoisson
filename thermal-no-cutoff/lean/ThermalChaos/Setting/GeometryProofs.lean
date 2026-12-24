module
public import ThermalChaos.Setting.Geometry
public import ThermalChaos.Infra.Torus.Periodize
public import Mathlib.MeasureTheory.Function.Floor

/-! Part E, GA block (`harness/blueprint/E-PROOFS.md` 1.1).  GA1–GA5 are proved here, verbatim from
`harness/blueprint/lean/GreenProofs.lean`, together with the conclusion of the frozen `geometry_facts`
(`ThermalChaos/Infra/Green.lean`, which is NOT imported here).  Sources: the Part C wrapping lemmas
(`Setting/Sanity.lean`, rewritten with `x - ⌊x⌋`) and `ThermalChaos/Infra/Torus/Periodize.lean`
(`unitCell_measurable`, `unitCell_volume`, imported). -/

@[expose] public section
namespace ThermalChaos.GreenProofs

open ThermalChaos MeasureTheory Set
open scoped ENNReal



/-- Helper (GA3): coordinatewise comparison gives comparison of norms. -/
theorem gp_norm_le_coord (v w : Pos) (h : ∀ i, |v i| ≤ |w i|) : ‖v‖ ≤ ‖w‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  apply Finset.sum_le_sum
  intro i _
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2

/-- Helper (GA3): `|r| ≤ |r + N|` for `r ∈ [-1/2, 1/2)` and `N ∈ ℤ`. -/
theorem gp_abs_frac_aux (r : ℝ) (N : ℤ) (h1 : -(1 / 2) ≤ r) (h2 : r < 1 / 2) :
    |r| ≤ |r + N| := by
  rcases lt_trichotomy N 0 with hN | hN | hN
  · have : (N : ℝ) ≤ -1 := by exact_mod_cast (show N ≤ -1 by omega)
    rcases abs_cases r with ⟨hr, _⟩ | ⟨hr, _⟩ <;>
      rcases abs_cases (r + N) with ⟨hs, _⟩ | ⟨hs, _⟩ <;> linarith
  · subst hN; simp
  · have : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    rcases abs_cases r with ⟨hr, _⟩ | ⟨hr, _⟩ <;>
      rcases abs_cases (r + N) with ⟨hs, _⟩ | ⟨hs, _⟩ <;> linarith

/-- Helper (GA3): distance of a real number to a shifted integer. -/
theorem gp_abs_frac_le (t : ℝ) (j : ℤ) : |t - ⌊t + 1 / 2⌋| ≤ |t + j| := by
  have h1 : ((⌊t + 1 / 2⌋ : ℤ) : ℝ) ≤ t + 1 / 2 := Int.floor_le _
  have h2 : t + 1 / 2 < ((⌊t + 1 / 2⌋ : ℤ) : ℝ) + 1 := Int.lt_floor_add_one _
  have e : t + j = (t - ⌊t + 1 / 2⌋) + ((⌊t + 1 / 2⌋ + j : ℤ) : ℝ) := by push_cast; ring
  rw [e]
  exact gp_abs_frac_aux _ _ (by linarith) (by linarith)

/-- Helper: the nearest-integer representative `x - ⌊x + 1/2⌋` coordinatewise (its shift is GA3's `k`). -/
noncomputable def gp_kv (v : Pos) : Pos :=
  WithLp.toLp 2 (fun i : Fin 3 => ((-⌊v i + 1 / 2⌋ : ℤ) : ℝ))



theorem ga_wrap (x : Pos) :
    wrapVec x ∈ cell ∧ x - wrapVec x ∈ lattice ∧ (x ∈ cell → wrapVec x = x) ∧
      ∀ k ∈ lattice, wrapVec (x + k) = wrapVec x := by
  refine ⟨wrapVec_mem_cell x, ?_, ?_, ?_⟩
  · show ∀ i, ∃ n : ℤ, (x - wrapVec x) i = (n : ℝ)
    intro i
    exact ⟨⌊x i⌋, by simp [wrapVec]⟩
  · intro hx
    have h0 : ∀ i, ⌊x i⌋ = 0 := fun i => Int.floor_eq_zero_iff.mpr ⟨(hx i).1, (hx i).2⟩
    ext i
    show x i - ((⌊x i⌋ : ℤ) : ℝ) = x i
    rw [h0 i]
    simp
  · intro k hk
    ext i
    obtain ⟨n, hn⟩ := hk i
    simp [wrapVec, hn]

theorem ga_cell : MeasurableSet cell ∧ (volume : Measure Pos) cell = 1 := by
  exact ⟨ThermalChaos.Torus.unitCell_measurable, ThermalChaos.Torus.unitCell_volume⟩

theorem ga_distance_attained (x y : Pos) :
    ∃ k ∈ lattice, distance .torus x y = ‖x - y + k‖ ∧
      ∀ k' ∈ lattice, distance .torus x y ≤ ‖x - y + k'‖ := by
  refine ⟨gp_kv (x - y), ?_, ?_, ?_⟩
  · show ∀ i, ∃ n : ℤ, (gp_kv (x - y)) i = (n : ℝ)
    intro i
    exact ⟨-⌊(x - y) i + 1 / 2⌋, rfl⟩
  · show ‖nearRepresentative (x - y)‖ = ‖x - y + gp_kv (x - y)‖
    congr 1
    ext i
    simp [nearRepresentative, gp_kv]
    ring
  · intro k' hk'
    show ‖nearRepresentative (x - y)‖ ≤ ‖x - y + k'‖
    apply gp_norm_le_coord
    intro i
    obtain ⟨n, hn⟩ := hk' i
    have e : (x - y + k') i = (x - y) i + (n : ℝ) := by simp [hn]
    rw [e]
    simpa [nearRepresentative] using gp_abs_frac_le ((x - y) i) n

/-- Helper: lattice is closed under addition. -/
theorem gp_lat_zero : (0 : Pos) ∈ lattice := by
  show ∀ i, ∃ n : ℤ, (0 : Pos) i = (n : ℝ)
  intro i
  exact ⟨0, by simp⟩

theorem gp_lat_add {a b : Pos} (ha : a ∈ lattice) (hb : b ∈ lattice) : a + b ∈ lattice := by
  show ∀ i, ∃ n : ℤ, (a + b) i = (n : ℝ)
  intro i
  obtain ⟨n, hn⟩ := ha i
  obtain ⟨m, hm⟩ := hb i
  exact ⟨n + m, by rw [PiLp.add_apply, hn, hm]; push_cast; ring⟩

theorem gp_lat_neg {a : Pos} (ha : a ∈ lattice) : -a ∈ lattice := by
  show ∀ i, ∃ n : ℤ, (-a) i = (n : ℝ)
  intro i
  obtain ⟨n, hn⟩ := ha i
  exact ⟨-n, by rw [PiLp.neg_apply, hn]; push_cast; ring⟩

theorem gp_lat_sub {a b : Pos} (ha : a ∈ lattice) (hb : b ∈ lattice) : a - b ∈ lattice := by
  show ∀ i, ∃ n : ℤ, (a - b) i = (n : ℝ)
  intro i
  obtain ⟨n, hn⟩ := ha i
  obtain ⟨m, hm⟩ := hb i
  exact ⟨n - m, by rw [PiLp.sub_apply, hn, hm]; push_cast; ring⟩

/-- Helper (GA4 ingredient): one-sided bound `d(x,y) ≤ d(x',y') + ‖x-x'‖ + ‖y-y'‖` (torus). -/
theorem gp_dle_shift (x y x' y' : Pos) :
    distance .torus x y ≤ distance .torus x' y' + ‖x - x'‖ + ‖y - y'‖ := by
  obtain ⟨k', hk', hd', -⟩ := ga_distance_attained x' y'
  obtain ⟨-, -, -, hmin⟩ := ga_distance_attained x y
  have h1 := hmin k' hk'
  have e : x - y + k' = (x' - y' + k') + ((x - x') - (y - y')) := by abel
  have h2 : ‖x - y + k'‖ ≤ ‖x' - y' + k'‖ + ‖x - x'‖ + ‖y - y'‖ := by
    rw [e]
    have := norm_add_le (x' - y' + k') ((x - x') - (y - y'))
    have := norm_sub_le (x - x') (y - y')
    linarith
  linarith

/-- Helper (GA3/GA5 ingredient): translating both arguments by lattice vectors does not change
the periodic distance (one inequality). -/
theorem gp_dist_le_shift (a b a' b' : Pos) (ha : a - a' ∈ lattice) (hb : b - b' ∈ lattice) :
    distance .torus a' b' ≤ distance .torus a b := by
  obtain ⟨k0, hk0, hd0, -⟩ := ga_distance_attained a b
  obtain ⟨-, -, -, hmin'⟩ := ga_distance_attained a' b'
  have hk : k0 + (a - a') - (b - b') ∈ lattice := gp_lat_sub (gp_lat_add hk0 ha) hb
  have h := hmin' _ hk
  have e : a' - b' + (k0 + (a - a') - (b - b')) = a - b + k0 := by abel
  rw [e, ← hd0] at h
  exact h



theorem ga_distance_lipschitz (g : Geometry) (x y x' y' : Pos) :
    |distance g x y - distance g x' y'| ≤ ‖x - x'‖ + ‖y - y'‖ := by
  cases g with
  | torus =>
    have h1 := gp_dle_shift x y x' y'
    have h2 := gp_dle_shift x' y' x y
    rw [norm_sub_rev x' x, norm_sub_rev y' y] at h2
    rw [abs_le]
    constructor <;> linarith
  | trap ω =>
    show |‖x - y‖ - ‖x' - y'‖| ≤ ‖x - x'‖ + ‖y - y'‖
    have e : x - y - (x' - y') = (x - x') - (y - y') := by abel
    have h := abs_norm_sub_norm_le (x - y) (x' - y')
    rw [e] at h
    exact h.trans (norm_sub_le _ _)

theorem ga_distance_lattice_invariant (x y k : Pos) (hk : k ∈ lattice) :
    distance .torus (x + k) y = distance .torus x y := by
  apply le_antisymm
  · exact gp_dist_le_shift x y (x + k) y (by rw [show x - (x + k) = -k by abel]; exact gp_lat_neg hk)
      (by rw [sub_self]; exact gp_lat_zero)
  · exact gp_dist_le_shift (x + k) y x y (by rw [show x + k - x = k by abel]; exact hk)
      (by rw [sub_self]; exact gp_lat_zero)

theorem ga_measurable (g : Geometry) :
    Measurable (wrap g) ∧ Measurable (project g) ∧
      MeasurableEmbedding (Subtype.val : Position g → Pos) := by
  have hc : ∀ i : Fin 3, Measurable (fun x : Pos => x i) := fun i =>
    (PiLp.continuous_apply 2 _ i).measurable
  cases g with
  | torus =>
    have hfl : ∀ i : Fin 3, Measurable (fun x : Pos => ((⌊x i⌋ : ℤ) : ℝ)) := fun i =>
      measurable_from_top.comp ((Int.measurable_floor (R := ℝ)).comp (hc i))
    have hwv : Measurable wrapVec := by
      unfold wrapVec
      have hg : Measurable (fun x : Pos => fun i : Fin 3 => x i - ((⌊x i⌋ : ℤ) : ℝ)) :=
        Measurable.of_eval fun i => (hc i).sub (hfl i)
      exact (PiLp.continuous_toLp 2 _).measurable.comp hg
    have hw : Measurable (wrap Geometry.torus) := hwv.subtype_mk
    refine ⟨hw, (hw.comp measurable_fst).prodMk measurable_snd, ?_⟩
    exact MeasurableEmbedding.subtypeVal ThermalChaos.Torus.unitCell_measurable
  | trap ω =>
    have hw : Measurable (wrap (Geometry.trap ω)) := measurable_id.subtype_mk
    refine ⟨hw, (hw.comp measurable_fst).prodMk measurable_snd, ?_⟩
    exact MeasurableEmbedding.subtypeVal MeasurableSet.univ

/-! ## GB. `torusGreen_exists_unique`, `torusGreen_facts`, `torusGreen_poisson_off` -/

/-! ## Proof of the frozen `geometry_facts` conclusion (assembled from GA1–GA5 and the lemmas below). -/

theorem gf_sinf (x y : Pos) :
    distance .torus x y = sInf {r | ∃ k ∈ lattice, r = ‖x - y + k‖} := by
  obtain ⟨k, hk, hd, hmin⟩ := ga_distance_attained x y
  have hL : IsLeast {r : ℝ | ∃ k ∈ lattice, r = ‖x - y + k‖} (distance .torus x y) := by
    refine ⟨⟨k, hk, hd⟩, ?_⟩
    rintro r ⟨k', hk', rfl⟩
    exact hmin k' hk'
  exact hL.csInf_eq.symm

theorem gf_props (g : Geometry) (x y : Pos) :
    0 ≤ distance g x y ∧ distance g x y ≤ ‖x - y‖ ∧
      (distance g x y = 0 ↔ x - y ∈ singularSet g) := by
  cases g with
  | torus =>
    obtain ⟨k, hk, hd, hmin⟩ := ga_distance_attained x y
    have h0 : 0 ≤ distance .torus x y := by rw [hd]; exact norm_nonneg _
    have hle : distance .torus x y ≤ ‖x - y‖ := by simpa using hmin 0 gp_lat_zero
    refine ⟨h0, hle, ?_⟩
    show distance .torus x y = 0 ↔ x - y ∈ lattice
    constructor
    · intro h
      have hz : x - y + k = 0 := by rw [hd] at h; exact norm_eq_zero.mp h
      have : x - y = -k := eq_neg_of_add_eq_zero_left hz
      rw [this]
      exact gp_lat_neg hk
    · intro hm
      have := hmin (-(x - y)) (gp_lat_neg hm)
      rw [add_neg_cancel, norm_zero] at this
      exact le_antisymm this h0
  | trap ω =>
    show 0 ≤ ‖x - y‖ ∧ ‖x - y‖ ≤ ‖x - y‖ ∧ (‖x - y‖ = 0 ↔ x - y ∈ ({0} : Set Pos))
    exact ⟨norm_nonneg _, le_refl _, by rw [Set.mem_singleton_iff, norm_eq_zero]⟩

theorem gf_cont (g : Geometry) : Continuous (fun p : Pos × Pos => distance g p.1 p.2) := by
  refine LipschitzWith.continuous (LipschitzWith.of_dist_le_mul (K := 2) ?_)
  rintro ⟨x, y⟩ ⟨x', y'⟩
  have h := ga_distance_lipschitz g x y x' y'
  have h1 : ‖x - x'‖ ≤ max ‖x - x'‖ ‖y - y'‖ := le_max_left _ _
  have h2 : ‖y - y'‖ ≤ max ‖x - x'‖ ‖y - y'‖ := le_max_right _ _
  rw [Prod.dist_eq]
  simp only [dist_eq_norm, Real.norm_eq_abs]
  norm_num
  linarith

theorem gf_tri (g : Geometry) (x y z : Pos) :
    distance g x z ≤ distance g x y + distance g y z := by
  cases g with
  | torus =>
    obtain ⟨k1, hk1, hd1, -⟩ := ga_distance_attained x y
    obtain ⟨k2, hk2, hd2, -⟩ := ga_distance_attained y z
    obtain ⟨-, -, -, hmin⟩ := ga_distance_attained x z
    have h := hmin (k1 + k2) (gp_lat_add hk1 hk2)
    have e : x - z + (k1 + k2) = (x - y + k1) + (y - z + k2) := by abel
    rw [e] at h
    rw [hd1, hd2]
    exact h.trans (norm_add_le _ _)
  | trap ω =>
    show ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖
    have e : x - z = (x - y) + (y - z) := by abel
    rw [e]
    exact norm_add_le _ _

theorem gf_symm (g : Geometry) (x y : Pos) : distance g x y = distance g y x := by
  cases g with
  | torus =>
    obtain ⟨k, hk, hd, hmin⟩ := ga_distance_attained x y
    obtain ⟨k', hk', hd', hmin'⟩ := ga_distance_attained y x
    have h1 := hmin' (-k) (gp_lat_neg hk)
    have e1 : y - x + -k = -(x - y + k) := by abel
    rw [e1, norm_neg, ← hd] at h1
    have h2 := hmin (-k') (gp_lat_neg hk')
    have e2 : x - y + -k' = -(y - x + k') := by abel
    rw [e2, norm_neg, ← hd'] at h2
    exact le_antisymm h2 h1
  | trap ω =>
    show ‖x - y‖ = ‖y - x‖
    exact norm_sub_rev x y

theorem gf_periodic (g : Geometry) (x y : Pos) :
    distance g (wrap g x).val (wrap g y).val = distance g x y := by
  cases g with
  | torus =>
    show distance .torus (wrapVec x) (wrapVec y) = distance .torus x y
    have hmx : wrapVec x - x ∈ lattice := by
      rw [← neg_sub]; exact gp_lat_neg (ga_wrap x).2.1
    have hmy : wrapVec y - y ∈ lattice := by
      rw [← neg_sub]; exact gp_lat_neg (ga_wrap y).2.1
    apply le_antisymm
    · exact gp_dist_le_shift x y (wrapVec x) (wrapVec y) (ga_wrap x).2.1 (ga_wrap y).2.1
    · exact gp_dist_le_shift (wrapVec x) (wrapVec y) x y hmx hmy
  | trap ω => rfl

theorem gf_proj_lift (g : Geometry) (z : Phase g) : project g (lift g z) = z := by
  cases g with
  | torus =>
    obtain ⟨⟨p, hp⟩, v⟩ := z
    have hpc : wrapVec p = p := (ga_wrap p).2.2.1 hp
    exact Prod.ext (Subtype.ext hpc) rfl
  | trap ω =>
    obtain ⟨⟨p, hp⟩, v⟩ := z
    rfl



/-- Conclusion of the frozen `geometry_facts` (K1), proved from GA1–GA5. -/
theorem geometry_facts_proof :
    MeasurableSet cell ∧ (volume : Measure Pos) cell = 1 ∧
    (∀ x, wrapVec x ∈ cell ∧ x-wrapVec x ∈ lattice) ∧
    (∀ x ∈ cell, wrapVec x=x) ∧
    (∀ x k : Pos, k ∈ lattice → wrapVec (x+k)=wrapVec x) ∧
    (∀ g, Measurable (wrap g) ∧ Measurable (project g) ∧
      ∀ z : Phase g, project g (lift g z)=z) ∧
    (∀ x y, distance .torus x y =
      sInf {r | ∃ k ∈ lattice, r=‖x-y+k‖}) ∧
    (∀ g x y, 0 ≤ distance g x y ∧ distance g x y ≤ ‖x-y‖ ∧
      (distance g x y = 0 ↔ x-y ∈ singularSet g)) ∧
    (∀ g, Continuous (fun p : Pos × Pos => distance g p.1 p.2)) ∧
    (∀ g x y z, distance g x z ≤ distance g x y + distance g y z) ∧
    (∀ g x y, distance g x y = distance g y x) ∧
    (∀ g x y, distance g (wrap g x).val (wrap g y).val = distance g x y) ∧
    (∀ g, MeasurableEmbedding (Subtype.val : Position g → Pos)) := by
  refine ⟨ga_cell.1, ga_cell.2, fun x => ⟨(ga_wrap x).1, (ga_wrap x).2.1⟩,
    fun x hx => (ga_wrap x).2.2.1 hx, fun x k hk => (ga_wrap x).2.2.2 k hk,
    fun g => ⟨(ga_measurable g).1, (ga_measurable g).2.1, fun z => gf_proj_lift g z⟩,
    gf_sinf, fun g x y => gf_props g x y, gf_cont, fun g x y z => gf_tri g x y z,
    fun g x y => gf_symm g x y, fun g x y => gf_periodic g x y, fun g => (ga_measurable g).2.2⟩

end ThermalChaos.GreenProofs
