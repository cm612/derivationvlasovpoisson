module

public import ChaosF.Section3.Proofs.EncTest3
public import ChaosF.Section3.Proofs.HistoryCont

/-! # Part F, Section 3: one bump per centre along the fixed set (FILE MkSmallA, prefix `mks_`)

The test function of one centre `c` of size `V` is `Θ_c(z) = ec_theta ((2V)⁻¹ • (z - c))`: it equals `1` for `‖z - c‖ ≤ 10 V`
and `0` for `‖z - c‖ ≥ 20 V`.  Its derivative along the transported marks of a fixed set `A` is the functional `ec_G` of
`EncTest3` with the size `2V`; `ec_G` is bounded by `L / V` times the acceleration, vanishes outside the ball of radius `20V`,
and is Lipschitz in the position with constant `2 (L2 + 2L) min(d, 2V) / (2V)²`.

This file proves: the one-centre values and bounds (`mks_theta_*`, `mks_G_*`), the lattice count (`mks_count`: at most
`43⁶` centres of a lattice of mesh `V` lie within `20V` of a point), continuity of the acceleration of the fixed set, and
the fundamental theorem of calculus for the sum over `A` (`mks_fund_sum`). -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 Set Filter Topology MeasureTheory Classical

variable {N : ℕ}

/-- The acceleration of the label `i` of the fixed set `A`: the force of the other labels of `A` plus the exterior `f`. -/
noncomputable def mks_acc (ζ : ℝ → ℝ) (ε : ℝ) (A : Finset (Fin N)) (f : ℝ → Fin N → Pos) (γ : ℝ → Config N)
    (i : Fin N) (u : ℝ) : Pos :=
  charge N • ∑ j ∈ A.erase i, coreForce ζ ε ((γ u i).1 - (γ u j).1) + f u i

lemma mks_theta_one {V : ℝ} (hV : 0 < V) {c z : Phase} (h : ‖z - c‖ ≤ 10 * V) :
    ec_theta ((2 * V)⁻¹ • (z - c)) = 1 := by
  apply ec_theta_one
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (by linarith))]
  rw [inv_mul_le_iff₀ (by linarith)]
  linarith

lemma mks_theta_zero {V : ℝ} (hV : 0 < V) {c z : Phase} (h : 20 * V ≤ ‖z - c‖) :
    ec_theta ((2 * V)⁻¹ • (z - c)) = 0 := by
  apply ec_theta_zero
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 (by linarith))]
  rw [le_inv_mul_iff₀ (by linarith)]
  linarith

lemma mks_G_bound {L H V u : ℝ} (hL0 : 0 ≤ L) (hL : ∀ x, ‖fderiv ℝ ec_theta x‖ ≤ L) (hH : 0 < H) (hV : 0 < V)
    (hu0 : 0 ≤ u) (hu : u ≤ 2 * H) (c z : Phase) (a : Pos) :
    ‖ec_G H (2 * V) c z u a‖ ≤ L / V * ‖a‖ := by
  refine (ec_G_bound_one hL0 hL c z a hH (by linarith) hu0 hu).trans (le_of_eq ?_)
  rw [mul_div_mul_left L V (two_ne_zero)]

lemma mks_G_lip {L L2 H V u : ℝ} (hL0 : 0 ≤ L) (hL2 : 0 ≤ L2) (hL : ∀ x, ‖fderiv ℝ ec_theta x‖ ≤ L)
    (hL2' : ∀ x y, ‖fderiv ℝ ec_theta x - fderiv ℝ ec_theta y‖ ≤ L2 * ‖x - y‖) (hH : 0 < H) (hV : 0 < V)
    (hu0 : 0 ≤ u) (hu : u ≤ 2 * H) (c z z' : Phase) (a : Pos) :
    ‖ec_G H (2 * V) c z u a - ec_G H (2 * V) c z' u a‖ ≤
      2 * (L2 + 2 * L) * min ‖z - z'‖ (2 * V) / (2 * V) ^ 2 * ‖a‖ :=
  ec_G_bound_two hL0 hL2 hL hL2' c z z' a hH (by linarith) hu0 hu

/-- Two reals within `20` of each other have floors within `21`. -/
lemma mks_floor_near {x y : ℝ} (h1 : x ≤ y + 20) (h2 : y ≤ x + 20) :
    ⌊y⌋ - 21 ≤ ⌊x⌋ ∧ ⌊x⌋ ≤ ⌊y⌋ + 21 := by
  have a1 : ⌊x⌋ ≤ ⌊y + 20⌋ := Int.floor_le_floor h1
  have a2 : ⌊y + 20⌋ = ⌊y⌋ + 20 := by
    have e : (20 : ℝ) = ((20 : ℤ) : ℝ) := by norm_num
    rw [e, Int.floor_add_intCast]
  have b1 : ⌊y⌋ ≤ ⌊x + 20⌋ := Int.floor_le_floor h2
  have b2 : ⌊x + 20⌋ = ⌊x⌋ + 20 := by
    have e : (20 : ℝ) = ((20 : ℤ) : ℝ) := by norm_num
    rw [e, Int.floor_add_intCast]
  constructor <;> omega

/-- A coordinate of a lattice point of mesh `V` is `V` times the floor of its quotient by `V`. -/
lemma mks_lat_floor {V : ℝ} (hV : 0 < V) {x : Pos} {a : Fin 3 → ℤ} (ha : ∀ i, x i = V * a i) (i : Fin 3) :
    x i = V * ⌊x i / V⌋ := by
  have e : x i / V = (a i : ℝ) := by rw [ha i]; field_simp
  rw [e, Int.floor_intCast, ha i]

/-- Coordinates of a vector are bounded by its norm. -/
lemma mks_coord_le (x : Pos) (i : Fin 3) : |x i| ≤ ‖x‖ :=
  RepulsiveChaos.finiteDim_coord_abs_le x i

lemma mks_fst_bd {z c : Phase} {i : Fin 3} {r : ℝ} (h : ‖z - c‖ ≤ r) : |c.1 i - z.1 i| ≤ r := by
  have h1 := mks_coord_le (z - c).1 i
  have h2 : ‖(z - c).1‖ ≤ ‖z - c‖ := norm_fst_le _
  have e : (z - c).1 i = z.1 i - c.1 i := by simp
  rw [e, abs_sub_comm] at h1
  linarith

lemma mks_snd_bd {z c : Phase} {i : Fin 3} {r : ℝ} (h : ‖z - c‖ ≤ r) : |c.2 i - z.2 i| ≤ r := by
  have h1 := mks_coord_le (z - c).2 i
  have h2 : ‖(z - c).2‖ ≤ ‖z - c‖ := norm_snd_le _
  have e : (z - c).2 i = z.2 i - c.2 i := by simp
  rw [e, abs_sub_comm] at h1
  linarith

/-- **Lattice count**: at most `43⁶` centres of mesh `V` lie within `20 V` of a point. -/
lemma mks_count {V : ℝ} (hV : 0 < V) (𝒞 : Finset Phase) (hlat : ∀ c ∈ 𝒞, ∃ a b : Fin 3 → ℤ,
    (∀ i, c.1 i = V * a i) ∧ ∀ i, c.2 i = V * b i) (z : Phase) :
    (𝒞.filter (fun c => ‖z - c‖ ≤ 20 * V)).card ≤ 43 ^ 6 := by
  classical
  set φ : Phase → (Fin 3 → ℤ) × (Fin 3 → ℤ) := fun c => (fun i => ⌊c.1 i / V⌋, fun i => ⌊c.2 i / V⌋) with hφ
  set T : Finset ((Fin 3 → ℤ) × (Fin 3 → ℤ)) :=
    (Fintype.piFinset fun i => Finset.Icc (⌊z.1 i / V⌋ - 21) (⌊z.1 i / V⌋ + 21)) ×ˢ
      (Fintype.piFinset fun i => Finset.Icc (⌊z.2 i / V⌋ - 21) (⌊z.2 i / V⌋ + 21)) with hT
  have hI : ∀ x : ℤ, (Finset.Icc (x - 21) (x + 21)).card = 43 := by
    intro x; rw [Int.card_Icc]; omega
  have hcardT : T.card = 43 ^ 6 := by
    rw [hT, Finset.card_product, Fintype.card_piFinset, Fintype.card_piFinset]
    simp only [hI, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  have key : ∀ x y : ℝ, |x - y| ≤ 20 * V → x / V ≤ y / V + 20 ∧ y / V ≤ x / V + 20 := by
    intro x y hxy
    have hab := abs_le.1 hxy
    constructor
    · have : x / V - y / V ≤ 20 := by
        rw [← sub_div]; exact (div_le_iff₀ hV).2 (by linarith [hab.2])
      linarith
    · have : y / V - x / V ≤ 20 := by
        rw [← sub_div]; exact (div_le_iff₀ hV).2 (by linarith [hab.1])
      linarith
  have hmaps : ∀ c ∈ 𝒞.filter (fun c => ‖z - c‖ ≤ 20 * V), φ c ∈ T := by
    intro c hc
    rw [Finset.mem_filter] at hc
    simp only [hT, hφ, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc]
    constructor
    · intro i
      exact mks_floor_near (key _ _ (mks_fst_bd hc.2)).1 (key _ _ (mks_fst_bd hc.2)).2
    · intro i
      exact mks_floor_near (key _ _ (mks_snd_bd hc.2)).1 (key _ _ (mks_snd_bd hc.2)).2
  have hinj : Set.InjOn φ ↑(𝒞.filter (fun c => ‖z - c‖ ≤ 20 * V)) := by
    intro c hc c' hc' heq
    rw [Finset.mem_coe, Finset.mem_filter] at hc hc'
    obtain ⟨a, b, ha, hb⟩ := hlat c hc.1
    obtain ⟨a', b', ha', hb'⟩ := hlat c' hc'.1
    have h1 : (fun i => ⌊c.1 i / V⌋) = (fun i => ⌊c'.1 i / V⌋) := congrArg Prod.fst heq
    have h2 : (fun i => ⌊c.2 i / V⌋) = (fun i => ⌊c'.2 i / V⌋) := congrArg Prod.snd heq
    refine Prod.ext (PiLp.ext fun i => ?_) (PiLp.ext fun i => ?_)
    · calc c.1 i = V * ⌊c.1 i / V⌋ := mks_lat_floor hV ha i
        _ = V * ⌊c'.1 i / V⌋ := by rw [congrFun h1 i]
        _ = c'.1 i := (mks_lat_floor hV ha' i).symm
    · calc c.2 i = V * ⌊c.2 i / V⌋ := mks_lat_floor hV hb i
        _ = V * ⌊c'.2 i / V⌋ := by rw [congrFun h2 i]
        _ = c'.2 i := (mks_lat_floor hV hb' i).symm
  calc (𝒞.filter (fun c => ‖z - c‖ ≤ 20 * V)).card
      ≤ T.card := Finset.card_le_card_of_injOn φ
        (fun c hc => Finset.mem_coe.2 (hmaps c (Finset.mem_coe.1 hc))) hinj
    _ = 43 ^ 6 := hcardT

/-- The continuity of the transported bump derivative along a path with acceleration `a`. -/
lemma mks_cont_G {Hs W T : ℝ} {c : Phase} {X V a : ℝ → Pos}
    (hX : ∀ u ∈ Icc 0 T, HasDerivWithinAt X (V u) (Icc 0 T) u)
    (hV : ∀ u ∈ Icc 0 T, HasDerivWithinAt V (a u) (Icc 0 T) u) (ha : ContinuousOn a (Icc 0 T)) :
    ContinuousOn (fun u => ec_G Hs W c (Sparse.mark Hs 0 u (X u, V u)) u (a u)) (Icc 0 T) := by
  have hY : ContinuousOn (fun u => W⁻¹ • (Sparse.mark Hs 0 u (X u, V u) - c)) (Icc 0 T) :=
    fun u hu => (((ec_mark_deriv hX hV hu).sub_const c).const_smul W⁻¹).continuousWithinAt
  have hfd : ContinuousOn (fun u => fderiv ℝ ec_theta (W⁻¹ • (Sparse.mark Hs 0 u (X u, V u) - c)))
      (Icc 0 T) :=
    (ec_theta_contDiff.continuous_fderiv (by norm_num)).comp_continuousOn hY
  have hq : ContinuousOn (fun u : ℝ => -(u / Hs)) (Icc 0 T) := (continuousOn_id.div_const Hs).neg
  have hpair : ContinuousOn (fun u => ((-(u / Hs) • a u, a u) : Phase)) (Icc 0 T) :=
    (hq.smul ha).prodMk ha
  have hW : ContinuousOn (fun u => W⁻¹ • ((-(u / Hs) • a u, a u) : Phase)) (Icc 0 T) :=
    hpair.const_smul W⁻¹
  unfold ec_G
  exact hfd.clm_apply hW

/-- The acceleration of a label of the fixed set is continuous on the interval of the system. -/
lemma mks_acc_cont {ζ : ℝ → ℝ} {ε : ℝ} {A : Finset (Fin N)} {γ : ℝ → Config N} {f : ℝ → Fin N → Pos} {T : ℝ}
    (hζ : ContinuousOn ζ (Ici 0)) (hε : 0 < ε) (hsys : Sparse.IsSystem ζ ε A 0 T γ f) {i : Fin N} (hi : i ∈ A) :
    ContinuousOn (fun u => mks_acc ζ ε A f γ i u) (Icc 0 T) := by
  have hsum : ContinuousOn (fun u => ∑ j ∈ A.erase i, coreForce ζ ε ((γ u i).1 - (γ u j).1)) (Icc 0 T) := by
    refine continuousOn_finsetSum _ (fun j hj => ?_)
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have hjA : j ∈ A := Finset.mem_of_mem_erase hj
    intro u hu
    have hx : (γ u i).1 - (γ u j).1 ≠ 0 := sub_ne_zero.2 (hsys.distinct u hu i hi j hjA hji.symm)
    have h1 : ContinuousWithinAt (fun u => (γ u i).1) (Icc 0 T) u :=
      (hsys.position i hi u hu).continuousWithinAt
    have h2 : ContinuousWithinAt (fun u => (γ u j).1) (Icc 0 T) u :=
      (hsys.position j hjA u hu).continuousWithinAt
    have hg : ContinuousWithinAt (fun u => (γ u i).1 - (γ u j).1) (Icc 0 T) u := h1.sub h2
    have hc : ContinuousAt (coreForce ζ ε) ((fun u => (γ u i).1 - (γ u j).1) u) := coreForce_contAt hζ hε hx
    exact ContinuousAt.comp_continuousWithinAt (f := fun u => (γ u i).1 - (γ u j).1) (x := u) hc hg
  exact (ContinuousOn.const_smul hsum (charge N)).add (hsys.exterior i hi)

/-- **Fundamental theorem for the fixed set**: the sum over `A` of the bump values at time `τ` minus those at time `0`
is the integral of the sum of the bump derivatives. -/
lemma mks_fund_sum {ζ : ℝ → ℝ} {ε : ℝ} {A : Finset (Fin N)} {γ : ℝ → Config N} {f : ℝ → Fin N → Pos} {T : ℝ}
    (hζ : ContinuousOn ζ (Ici 0)) (hε : 0 < ε) (hsys : Sparse.IsSystem ζ ε A 0 T γ f)
    {Hs V : ℝ} {c : Phase} {τ : ℝ} (hτ : τ ∈ Icc 0 T) :
    ∑ i ∈ A, ec_theta ((2 * V)⁻¹ • (Sparse.mark Hs 0 τ (γ τ i) - c)) -
      ∑ i ∈ A, ec_theta ((2 * V)⁻¹ • (Sparse.mark Hs 0 0 (γ 0 i) - c)) =
    ∫ u in (0 : ℝ)..τ, ∑ i ∈ A, ec_G Hs (2 * V) c (Sparse.mark Hs 0 u (γ u i)) u (mks_acc ζ ε A f γ i u) := by
  have h0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hτ.1.trans hτ.2⟩
  have hsub : Icc 0 τ ⊆ Icc 0 T := Icc_subset_Icc le_rfl hτ.2
  have hint : ∀ i ∈ A, IntervalIntegrable (fun u => ec_G Hs (2 * V) c (Sparse.mark Hs 0 u (γ u i)) u
      (mks_acc ζ ε A f γ i u)) MeasureTheory.volume 0 τ := by
    intro i hi
    have hc := mks_cont_G (Hs := Hs) (W := 2 * V) (c := c) (X := fun u => (γ u i).1)
      (V := fun u => (γ u i).2) (a := fun u => mks_acc ζ ε A f γ i u)
      (fun u hu => hsys.position i hi u hu) (fun u hu => hsys.velocity i hi u hu)
      (mks_acc_cont hζ hε hsys hi)
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hτ.1]
    exact hc.mono hsub
  rw [← Finset.sum_sub_distrib, intervalIntegral.integral_finsetSum hint]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have key := ec_integral_abs (Hs := Hs) (Wr := 2 * V) (c := c) (X := fun u => (γ u i).1)
    (V := fun u => (γ u i).2) (a := fun u => mks_acc ζ ε A f γ i u)
    (fun u hu => hsys.position i hi u hu) (fun u hu => hsys.velocity i hi u hu)
    (mks_acc_cont hζ hε hsys hi) h0 hτ hτ.1
  rw [← key]

end ChaosF.Proofs
