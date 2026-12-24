module
public import ThermalChaos.Final.Gibbs.Radial
public import ThermalChaos.Infra.Green
public import ThermalChaos.Infra.OneSided.Partition.Split

/-! Gate E2b, block T, package FN-1, part 2: the Gibbs weight of an attracting pair is not integrable.
Plan lemmas `gd_weight_lower`, `gd_region` (E-PROOFS-MAIN section 1.5), frozen statement
`attractive_gibbs_diverges` (`Final/Divergence.lean`, not imported here).

Route: `exp(κ G(v)) ≥ c |v|^{-3}` for small `v ≠ 0` (`G ≥ 1/(2|v|)` near the origin, `exp u ≥ u³/6`);
place the `N` particles in pairwise disjoint boxes (particles 0 and 1 in nearby boxes, the pair
region of radius `a` around `x_0`), bound all other pair energies and kinetic energies below by
constants, and integrate the pair weight `|x_0 - x_1|^{-3}` over `x_1 ∈ ball(x_0, a)`, which is `∞` by
`gd_radial_divergence` (translation invariance). -/

@[expose] public section
namespace ThermalChaos.FinalProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

/-- Exponential lower bound `exp u ≥ u³/6` for `u ≥ 0`. -/
theorem gd_exp_cube (u : ℝ) (hu : 0 ≤ u) : u ^ 3 / 6 ≤ Real.exp u := by
  have h := Real.pow_div_factorial_le_exp u hu 3
  norm_num [Nat.factorial] at h
  linarith

/-- The attractive weight dominates `|v|^{-3}` for small `v ≠ 0` (both geometries). -/
theorem gd_weight_norm (g : Geometry) (κ : ℝ) (hκ : 0 < κ) :
    ∃ a c : ℝ, 0 < a ∧ 0 < c ∧ ∀ v : Pos, 0 < ‖v‖ → ‖v‖ ≤ a →
      c * ‖v‖ ^ (-3 : ℝ) ≤ Real.exp (κ * green g v) := by
  cases g with
  | trap ω =>
    refine ⟨1, κ ^ 3 / 6, one_pos, div_pos (pow_pos hκ 3) (by norm_num), fun v hv0 _ => ?_⟩
    have hgv : green (.trap ω) v = ‖v‖⁻¹ := rfl
    rw [hgv, gd_rpow_neg_three _ hv0]
    refine le_trans (le_of_eq ?_) (gd_exp_cube _ (mul_nonneg hκ.le (by positivity)))
    ring
  | torus =>
    obtain ⟨hTG, -⟩ := torusGreen_facts
    obtain ⟨R, hR0, hR12, h, hh, hRh⟩ := hTG.singular
    obtain ⟨C, hC⟩ :=
      (isCompact_closedBall (0 : Pos) (R / 2)).exists_bound_of_continuousOn hh.continuous.continuousOn
    set M : ℝ := |C| + 1 with hM
    have hM0 : 0 < M := by rw [hM]; positivity
    refine ⟨min (R / 2) (1 / (2 * M)), κ ^ 3 / 48,
      lt_min (by linarith) (div_pos one_pos (by linarith)),
      div_pos (pow_pos hκ 3) (by norm_num), fun v hv0 hva => ?_⟩
    have hva1 : ‖v‖ ≤ R / 2 := le_trans hva (min_le_left _ _)
    have hva2 : ‖v‖ ≤ 1 / (2 * M) := le_trans hva (min_le_right _ _)
    have hvR : ‖v‖ < R := by linarith
    have hhv : |h v| ≤ M := by
      have hmem : v ∈ Metric.closedBall (0 : Pos) (R / 2) := by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hva1
      have := hC v hmem
      rw [Real.norm_eq_abs] at this
      linarith [le_abs_self C]
    have hG : green Geometry.torus v = ‖v‖⁻¹ + h v := by
      show torusGreen v = _
      rw [hRh v hv0 hvR]
      rfl
    have hinv : 2 * M ≤ ‖v‖⁻¹ := by
      rw [← one_div, le_div_iff₀ hv0]
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * M)).mp hva2
      linarith
    have hGlow : ‖v‖⁻¹ / 2 ≤ green Geometry.torus v := by
      rw [hG]
      linarith [neg_abs_le (h v)]
    have hu : 0 ≤ κ * (‖v‖⁻¹ / 2) := mul_nonneg hκ.le (by positivity)
    have hcalc : κ ^ 3 / 48 * ‖v‖ ^ (-3 : ℝ) = (κ * (‖v‖⁻¹ / 2)) ^ 3 / 6 := by
      rw [gd_rpow_neg_three _ hv0]
      ring
    rw [hcalc]
    refine le_trans (gd_exp_cube _ hu) (Real.exp_le_exp.mpr ?_)
    exact mul_le_mul_of_nonneg_left hGlow hκ.le

theorem gd_q_pos (N : ℕ) (hN : 2 ≤ N) : 0 < q N := by
  unfold q
  have : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  exact inv_pos.mpr this

/-! ### Geometry of the particle boxes -/

/-- Box centers: `c_k = ((k+1/2)/N, 1/2, 1/2)`. -/
noncomputable def gdCen (N k : ℕ) : Pos :=
  WithLp.toLp 2 ![((k : ℝ) + 1 / 2) / N, 1 / 2, 1 / 2]

/-- Center index: particles `0` and `1` share the center `c_0`. -/
def gdIdx (N : ℕ) (i : Fin N) : ℕ := if (i : ℕ) ≤ 1 then 0 else (i : ℕ)

/-- Radius: `r = 1/(4N)` for particle `0` and `k ≥ 2`, `2r` for particle `1`. -/
noncomputable def gdRad (N : ℕ) (i : Fin N) : ℝ :=
  if (i : ℕ) = 1 then 2 * (1 / (4 * (N : ℝ))) else 1 / (4 * (N : ℝ))

/-- The open box of particle `i`. -/
noncomputable def gdBall (N : ℕ) (i : Fin N) : Set Pos :=
  Metric.ball (gdCen N (gdIdx N i)) (gdRad N i)

theorem gdCen_apply (N k : ℕ) :
    gdCen N k 0 = ((k : ℝ) + 1 / 2) / N ∧ gdCen N k 1 = 1 / 2 ∧ gdCen N k 2 = 1 / 2 := by
  simp [gdCen]

/-- Coordinate bound for centers: `|a-b|/N ≤ ‖c_a - c_b‖`. -/
theorem gdCen_dist_ge (N a b : ℕ) : |((a : ℝ) - b) / N| ≤ ‖gdCen N a - gdCen N b‖ := by
  have h := PiLp.norm_apply_le (gdCen N a - gdCen N b) 0
  rw [Real.norm_eq_abs] at h
  have e : (gdCen N a - gdCen N b) 0 = ((a : ℝ) - b) / N := by
    rw [PiLp.sub_apply, (gdCen_apply N a).1, (gdCen_apply N b).1]
    ring
  rw [e] at h
  exact h

theorem gdIdx_le (N : ℕ) (i : Fin N) : gdIdx N i + 1 ≤ N := by
  unfold gdIdx
  have := i.isLt
  split_ifs <;> omega

theorem gdRad_pos (N : ℕ) (hN : 2 ≤ N) (i : Fin N) : 0 < gdRad N i := by
  unfold gdRad
  have : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h4 : (0 : ℝ) < 1 / (4 * (N : ℝ)) := div_pos one_pos (by linarith)
  split_ifs <;> linarith

theorem gdRad_le (N : ℕ) (i : Fin N) : gdRad N i ≤ 2 * (1 / (4 * (N : ℝ))) := by
  unfold gdRad
  have h0 : (0 : ℝ) ≤ 1 / (4 * (N : ℝ)) := by positivity
  split_ifs <;> linarith

/-- Two different particles, not the pair `{0,1}`, have disjoint boxes. -/
theorem gdBall_disjoint (N : ℕ) (hN : 2 ≤ N) (i j : Fin N) (hij : i ≠ j)
    (hnot : ¬ ((i : ℕ) = 0 ∧ (j : ℕ) = 1) ∧ ¬ ((i : ℕ) = 1 ∧ (j : ℕ) = 0))
    (x y : Pos) (hx : x ∈ gdBall N i) (hy : y ∈ gdBall N j) : x ≠ y := by
  have hv : (i : ℕ) ≠ (j : ℕ) := fun h => hij (Fin.ext h)
  have hidx : gdIdx N i ≠ gdIdx N j := by
    unfold gdIdx
    split_ifs <;> omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hcen : 1 / (N : ℝ) ≤ dist (gdCen N (gdIdx N i)) (gdCen N (gdIdx N j)) := by
    rw [dist_eq_norm]
    refine le_trans ?_ (gdCen_dist_ge N (gdIdx N i) (gdIdx N j))
    have h1 : (1 : ℝ) ≤ |((gdIdx N i : ℕ) : ℝ) - (gdIdx N j : ℕ)| := by
      rcases Nat.lt_or_gt_of_ne hidx with h | h
      · have : ((gdIdx N i : ℕ) : ℝ) + 1 ≤ (gdIdx N j : ℕ) := by exact_mod_cast h
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
        linarith
      · have : ((gdIdx N j : ℕ) : ℝ) + 1 ≤ (gdIdx N i : ℕ) := by exact_mod_cast h
        rw [abs_of_nonneg (by linarith)]
        linarith
    rw [abs_div, abs_of_pos hNpos]
    exact div_le_div_of_nonneg_right h1 hNpos.le
  have hrad : gdRad N i + gdRad N j ≤ 3 * (1 / (4 * (N : ℝ))) := by
    unfold gdRad
    have h0 : (0 : ℝ) ≤ 1 / (4 * (N : ℝ)) := by positivity
    split_ifs <;> first | omega | linarith
  have e4 : (1 : ℝ) / N = 4 * (1 / (4 * (N : ℝ))) := by
    field_simp
  have hx' : dist (gdCen N (gdIdx N i)) x < gdRad N i := by
    have hx0 : x ∈ Metric.ball (gdCen N (gdIdx N i)) (gdRad N i) := hx
    rw [Metric.mem_ball] at hx0; rwa [dist_comm] at hx0
  have hy' : dist y (gdCen N (gdIdx N j)) < gdRad N j := by
    have hy0 : y ∈ Metric.ball (gdCen N (gdIdx N j)) (gdRad N j) := hy
    rwa [Metric.mem_ball] at hy0
  have hd := dist_triangle4 (gdCen N (gdIdx N i)) x y (gdCen N (gdIdx N j))
  have hxy : 1 / (4 * (N : ℝ)) < dist x y := by linarith
  intro h
  rw [h, dist_self] at hxy
  have : (0 : ℝ) < 1 / (4 * (N : ℝ)) := div_pos one_pos (by linarith)
  linarith

theorem gdCen_norm_le (N k : ℕ) (hk : k + 1 ≤ N) : ‖gdCen N k‖ ≤ 2 := by
  have hN : (0 : ℝ) < N := by
    have : (0 : ℕ) < N := by omega
    exact_mod_cast this
  have hk' : ((k : ℝ) + 1) ≤ N := by exact_mod_cast hk
  have hc0 : ((k : ℝ) + 1 / 2) / N ≤ 1 := by
    rw [div_le_one hN]; linarith
  have hc0' : 0 ≤ ((k : ℝ) + 1 / 2) / N := by positivity
  have hsq : ‖gdCen N k‖ ^ 2 = ∑ i : Fin 3, (gdCen N k i) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
  rw [Fin.sum_univ_three] at hsq
  obtain ⟨e0, e1, e2⟩ := gdCen_apply N k
  rw [e0, e1, e2] at hsq
  have hn : 0 ≤ ‖gdCen N k‖ := norm_nonneg _
  nlinarith

theorem gdBall_coord (N : ℕ) (hN : 2 ≤ N) (i : Fin N) (x : Pos) (hx : x ∈ gdBall N i) (k : Fin 3) :
    |x k - gdCen N (gdIdx N i) k| < 1 / (2 * (N : ℝ)) := by
  have hd : dist x (gdCen N (gdIdx N i)) < gdRad N i := hx
  have h := PiLp.norm_apply_le (x - gdCen N (gdIdx N i)) k
  rw [PiLp.sub_apply, Real.norm_eq_abs] at h
  rw [dist_eq_norm] at hd
  have hr := gdRad_le N i
  have e : 2 * (1 / (4 * (N : ℝ))) = 1 / (2 * (N : ℝ)) := by
    have : (N : ℝ) ≠ 0 := by
      have : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
      exact this.ne'
    field_simp
    ring
  linarith

theorem gdBall_norm_lt (N : ℕ) (hN : 2 ≤ N) (i : Fin N) (x : Pos) (hx : x ∈ gdBall N i) :
    ‖x‖ < 3 := by
  have hd : dist x (gdCen N (gdIdx N i)) < gdRad N i := hx
  rw [dist_eq_norm] at hd
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hr : gdRad N i ≤ 1 := by
    have := gdRad_le N i
    have h2 : 2 * (1 / (4 * (N : ℝ))) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]
      linarith
    linarith
  have hc := gdCen_norm_le N (gdIdx N i) (gdIdx_le N i)
  have h := norm_add_le (x - gdCen N (gdIdx N i)) (gdCen N (gdIdx N i))
  rw [sub_add_cancel] at h
  linarith

theorem gdBall_cell (N : ℕ) (hN : 2 ≤ N) (i : Fin N) (x : Pos) (hx : x ∈ gdBall N i) :
    x ∈ cell := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  set t : ℝ := 1 / (N : ℝ) with ht
  have htpos : 0 < t := div_pos one_pos hNpos
  have hNt : (N : ℝ) * t = 1 := by rw [ht]; field_simp
  have ht2 : t ≤ 1 / 2 := by nlinarith
  have hk1 : ((gdIdx N i : ℕ) : ℝ) + 1 ≤ N := by exact_mod_cast gdIdx_le N i
  have hk0 : (0 : ℝ) ≤ ((gdIdx N i : ℕ) : ℝ) := Nat.cast_nonneg _
  have hkt0 : 0 ≤ ((gdIdx N i : ℕ) : ℝ) * t := mul_nonneg hk0 htpos.le
  have hkt : ((gdIdx N i : ℕ) : ℝ) * t + t ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_right hk1 htpos.le]
  have hr : 1 / (2 * (N : ℝ)) = t / 2 := by rw [ht]; field_simp
  have hc0 : (((gdIdx N i : ℕ) : ℝ) + 1 / 2) / N = (((gdIdx N i : ℕ) : ℝ) + 1 / 2) * t := by
    rw [ht]; ring
  have hcoord : ∀ k : Fin 3, |x k - gdCen N (gdIdx N i) k| < t / 2 := fun k => by
    have := gdBall_coord N hN i x hx k
    rwa [hr] at this
  show ∀ k : Fin 3, 0 ≤ x k ∧ x k < 1
  intro k
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  rcases hk with rfl | rfl | rfl
  · have h := hcoord 0
    rw [(gdCen_apply N (gdIdx N i)).1, hc0] at h
    rw [abs_lt] at h
    constructor <;> nlinarith [h.1, h.2]
  · have h := hcoord 1
    rw [(gdCen_apply N (gdIdx N i)).2.1] at h
    rw [abs_lt] at h
    constructor <;> linarith [h.1, h.2]
  · have h := hcoord 2
    rw [(gdCen_apply N (gdIdx N i)).2.2] at h
    rw [abs_lt] at h
    constructor <;> linarith [h.1, h.2]

theorem gdBall_sub_domain (g : Geometry) (N : ℕ) (hN : 2 ≤ N) (i : Fin N) :
    gdBall N i ⊆ positionDomain g := by
  cases g with
  | torus => exact fun x hx => gdBall_cell N hN i x hx
  | trap ω => intro x _; simp [positionDomain]

/-- Sum lower bound: the pair `(i0, i1)` term is kept, all other pair terms are `≥ -C`. -/
theorem gd_sum_lb (N : ℕ) (hN : 2 ≤ N) (i0 i1 : Fin N) (h0 : (i0 : ℕ) = 0) (h1 : (i1 : ℕ) = 1)
    (f : Fin N → Fin N → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hf : ∀ i j : Fin N, i < j → ¬ ((i : ℕ) = 0 ∧ (j : ℕ) = 1) → -C ≤ f i j) :
    f i0 i1 - 2 * C * (N : ℝ) ^ 2 ≤ ∑ i, ∑ j ∈ Finset.Ioi i, f i j := by
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hcardN : ∀ i : Fin N, ((Finset.Ioi i).card : ℝ) ≤ N := by
    intro i
    have := Finset.card_le_univ (Finset.Ioi i)
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have hrow : ∀ i : Fin N, (i : ℕ) ≠ 0 → -(C * N) ≤ ∑ j ∈ Finset.Ioi i, f i j := by
    intro i hi
    have h1 : ∀ j ∈ Finset.Ioi i, -C ≤ f i j := by
      intro j hj
      apply hf i j (Finset.mem_Ioi.mp hj)
      rintro ⟨h0', -⟩
      exact hi h0'
    have h2 := Finset.card_nsmul_le_sum (Finset.Ioi i) (f i) (-C) h1
    rw [nsmul_eq_mul] at h2
    have hc := hcardN i
    nlinarith
  have hmem : i1 ∈ Finset.Ioi i0 := by
    rw [Finset.mem_Ioi, Fin.lt_def]
    omega
  have hrow0 : f i0 i1 - C * N ≤ ∑ j ∈ Finset.Ioi i0, f i0 j := by
    rw [← Finset.add_sum_erase _ _ hmem]
    have h1 : ∀ j ∈ (Finset.Ioi i0).erase i1, -C ≤ f i0 j := by
      intro j hj
      obtain ⟨hne, hj'⟩ := Finset.mem_erase.mp hj
      apply hf i0 j (Finset.mem_Ioi.mp hj')
      rintro ⟨-, h1'⟩
      exact hne (Fin.ext (h1'.trans h1.symm))
    have h2 := Finset.card_nsmul_le_sum _ _ _ h1
    rw [nsmul_eq_mul] at h2
    have hc : (((Finset.Ioi i0).erase i1).card : ℝ) ≤ N := by
      have := Finset.card_le_univ ((Finset.Ioi i0).erase i1)
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    nlinarith
  rw [← Finset.add_sum_erase Finset.univ (fun i => ∑ j ∈ Finset.Ioi i, f i j) (Finset.mem_univ i0)]
  have hcardU : ((Finset.univ.erase i0).card : ℝ) ≤ N := by
    have := Finset.card_le_univ (Finset.univ.erase i0)
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have hrest : -(C * N) * N ≤ ∑ i ∈ Finset.univ.erase i0, ∑ j ∈ Finset.Ioi i, f i j := by
    have h2 := Finset.card_nsmul_le_sum (Finset.univ.erase i0)
      (fun i => ∑ j ∈ Finset.Ioi i, f i j) (-(C * N))
      (fun i hi => hrow i (fun h => (Finset.ne_of_mem_erase hi) (Fin.ext (by rw [h]; exact h0.symm))))
    rw [nsmul_eq_mul] at h2
    have hm := mul_le_mul_of_nonneg_right hcardU (show (0 : ℝ) ≤ C * N from mul_nonneg hC (by linarith))
    nlinarith [hm]
  have hsq : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  nlinarith

/-- `W` is bounded on the boxes (`‖x‖ < 3`). -/
theorem gd_W_bound (g : Geometry) : ∃ Wb : ℝ, ∀ x : Pos, ‖x‖ < 3 → W g x ≤ Wb := by
  cases g with
  | torus => exact ⟨0, fun x _ => le_refl _⟩
  | trap ω =>
    refine ⟨ω ^ 2 * 9 / 2, fun x hx => ?_⟩
    show ω ^ 2 * ‖x‖ ^ 2 / 2 ≤ ω ^ 2 * 9 / 2
    have h1 : ‖x‖ ^ 2 ≤ 9 := by nlinarith [norm_nonneg x]
    have h2 : 0 ≤ ω ^ 2 := sq_nonneg ω
    nlinarith

/-- The particle boxes in phase space: position in `gdBall`, velocity in the unit ball. -/
def gdPhaseBox (g : Geometry) (N : ℕ) (i : Fin N) : Set (Phase g) :=
  {z | z.1.val ∈ gdBall N i ∧ ‖z.2‖ < 1}

/-- Pointwise lower bound of the Gibbs weight of the attracting system on the particle boxes. -/
theorem gd_pointwise (g : Geometry) (hg : ValidGeometry g) (β : ℝ) (hβ : 0 < β) (m : ℕ) :
    ∃ a cs : ℝ, 0 < a ∧ a ≤ 1 / (4 * ((m + 2 : ℕ) : ℝ)) ∧ 0 < cs ∧
      ∀ Z : Config g (m + 2), (∀ i : Fin (m + 2), Z i ∈ gdPhaseBox g (m + 2) i) →
        ∀ v : Pos, v = (Z 0).1.val - (Z 1).1.val → 0 < ‖v‖ → ‖v‖ ≤ a →
          cs * ‖v‖ ^ (-3 : ℝ) ≤ Real.exp (-β * hamiltonian g .attract Z) := by
  obtain ⟨Wb, hWb⟩ := gd_W_bound g
  obtain ⟨C, hC0, -, -, -, hneg, -⟩ := green_bounds g hg
  have hN2 : 2 ≤ m + 2 := by omega
  have hNr : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast hN2
  have hqN : q (m + 2) * ((m + 2 : ℕ) : ℝ) = 1 := by
    unfold q
    have : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp
  have hκ : 0 < β * q (m + 2) := mul_pos hβ (gd_q_pos _ hN2)
  obtain ⟨a0, c0, ha0, hc0, hw⟩ := gd_weight_norm g (β * q (m + 2)) hκ
  have hr4 : (0 : ℝ) < 1 / (4 * ((m + 2 : ℕ) : ℝ)) := by positivity
  refine ⟨min a0 (1 / (4 * ((m + 2 : ℕ) : ℝ))),
    Real.exp (-β * (((m + 2 : ℕ) : ℝ) * (1 / 2 + Wb))) * c0 *
      Real.exp (-(2 * β * C * ((m + 2 : ℕ) : ℝ))),
    lt_min ha0 hr4, min_le_right _ _, mul_pos (mul_pos (Real.exp_pos _) hc0) (Real.exp_pos _), ?_⟩
  intro Z hZ v hv hv0 hva
  have hva0 : ‖v‖ ≤ a0 := le_trans hva (min_le_left _ _)
  subst hv
  -- Hamiltonian splitting
  have hHam : hamiltonian g .attract Z =
      (∑ i : Fin (m + 2), (‖(Z i).2‖ ^ 2 / 2 + W g (Z i).1.val)) -
        q (m + 2) * ∑ i : Fin (m + 2), ∑ j ∈ Finset.Ioi i,
          green g ((Z i).1.val - (Z j).1.val) := by
    unfold hamiltonian
    simp [Sign.val]
  -- kinetic and potential energy are bounded above on the boxes
  have hK : (∑ i : Fin (m + 2), (‖(Z i).2‖ ^ 2 / 2 + W g (Z i).1.val)) ≤
      ((m + 2 : ℕ) : ℝ) * (1 / 2 + Wb) := by
    have h1 : ∀ i : Fin (m + 2), ‖(Z i).2‖ ^ 2 / 2 + W g (Z i).1.val ≤ 1 / 2 + Wb := by
      intro i
      have hi : (Z i).1.val ∈ gdBall (m + 2) i ∧ ‖(Z i).2‖ < 1 := hZ i
      have hx3 := gdBall_norm_lt (m + 2) hN2 i _ hi.1
      have hw3 := hWb _ hx3
      have hv1 := hi.2
      nlinarith [norm_nonneg (Z i).2]
    calc (∑ i : Fin (m + 2), (‖(Z i).2‖ ^ 2 / 2 + W g (Z i).1.val))
        ≤ ∑ _i : Fin (m + 2), (1 / 2 + Wb) := Finset.sum_le_sum (fun i _ => h1 i)
      _ = ((m + 2 : ℕ) : ℝ) * (1 / 2 + Wb) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  -- the pair sum: the pair (0,1) is kept, all other pair energies are bounded below
  have hS := gd_sum_lb (m + 2) hN2 0 1 (Fin.val_zero _) (Fin.val_one _)
    (fun i j => green g ((Z i).1.val - (Z j).1.val)) C hC0.le (by
      intro i j hij hnot
      have hmi : (Z i).1.val ∈ gdBall (m + 2) i ∧ ‖(Z i).2‖ < 1 := hZ i
      have hmj : (Z j).1.val ∈ gdBall (m + 2) j ∧ ‖(Z j).2‖ < 1 := hZ j
      have hne : (Z i).1.val ≠ (Z j).1.val :=
        gdBall_disjoint (m + 2) hN2 i j (ne_of_lt hij)
          ⟨hnot, fun h => by obtain ⟨h1, h2⟩ := h; have : (i : ℕ) < j := hij; omega⟩
          _ _ hmi.1 hmj.1
      have hpos : (Z i).1 ≠ (Z j).1 := fun h => hne (congrArg Subtype.val h)
      have hsing := OneSidedProofs.oj_sub_ne_singular g (Z i).1 (Z j).1 hpos
      exact (hneg _ hsing).1)
  -- the exponential bounds
  have hexp1 : Real.exp (-β * (((m + 2 : ℕ) : ℝ) * (1 / 2 + Wb))) ≤
      Real.exp (-β * (∑ i : Fin (m + 2), (‖(Z i).2‖ ^ 2 / 2 + W g (Z i).1.val))) := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left hK hβ.le
    linarith
  have hvw := hw _ hv0 hva0
  have hexp2 : c0 * ‖(Z 0).1.val - (Z 1).1.val‖ ^ (-3 : ℝ) * Real.exp (-(2 * β * C * ((m + 2 : ℕ) : ℝ))) ≤
      Real.exp (β * q (m + 2) * ∑ i : Fin (m + 2), ∑ j ∈ Finset.Ioi i,
          green g ((Z i).1.val - (Z j).1.val)) := by
    have e : β * q (m + 2) * (2 * C * ((m + 2 : ℕ) : ℝ) ^ 2) = 2 * β * C * ((m + 2 : ℕ) : ℝ) := by
      linear_combination (2 * β * C * ((m + 2 : ℕ) : ℝ)) * hqN
    have hm := mul_le_mul_of_nonneg_left hS hκ.le
    calc c0 * ‖(Z 0).1.val - (Z 1).1.val‖ ^ (-3 : ℝ) * Real.exp (-(2 * β * C * ((m + 2 : ℕ) : ℝ)))
        ≤ Real.exp (β * q (m + 2) * green g ((Z 0).1.val - (Z 1).1.val)) *
            Real.exp (-(2 * β * C * ((m + 2 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_right hvw (Real.exp_pos _).le
      _ = Real.exp (β * q (m + 2) * green g ((Z 0).1.val - (Z 1).1.val) -
            2 * β * C * ((m + 2 : ℕ) : ℝ)) := by
          rw [← Real.exp_add]; congr 1
      _ ≤ _ := by
          apply Real.exp_le_exp.mpr
          linarith
  rw [hHam]
  calc (Real.exp (-β * (((m + 2 : ℕ) : ℝ) * (1 / 2 + Wb))) * c0 *
        Real.exp (-(2 * β * C * ((m + 2 : ℕ) : ℝ)))) * ‖(Z 0).1.val - (Z 1).1.val‖ ^ (-3 : ℝ)
      = Real.exp (-β * (((m + 2 : ℕ) : ℝ) * (1 / 2 + Wb))) *
          (c0 * ‖(Z 0).1.val - (Z 1).1.val‖ ^ (-3 : ℝ) * Real.exp (-(2 * β * C * ((m + 2 : ℕ) : ℝ)))) := by
        ring
    _ ≤ Real.exp (-β * (∑ i : Fin (m + 2), (‖(Z i).2‖ ^ 2 / 2 + W g (Z i).1.val))) *
          Real.exp (β * q (m + 2) * ∑ i : Fin (m + 2), ∑ j ∈ Finset.Ioi i,
            green g ((Z i).1.val - (Z j).1.val)) :=
        mul_le_mul hexp1 hexp2
          (mul_nonneg (mul_nonneg hc0.le (Real.rpow_nonneg (norm_nonneg _) _))
            (Real.exp_pos _).le)
          (Real.exp_pos _).le
    _ = Real.exp (-β * ((∑ i : Fin (m + 2), (‖(Z i).2‖ ^ 2 / 2 + W g (Z i).1.val)) -
          q (m + 2) * ∑ i : Fin (m + 2), ∑ j ∈ Finset.Ioi i,
            green g ((Z i).1.val - (Z j).1.val))) := by
        rw [← Real.exp_add]; congr 1; ring

/-! ### Measure-theoretic helpers -/

theorem gdIdx_zero (N : ℕ) (i : Fin N) (hi : (i : ℕ) = 0) : gdIdx N i = 0 := by
  unfold gdIdx; simp [hi]

theorem gdIdx_one (N : ℕ) (i : Fin N) (hi : (i : ℕ) = 1) : gdIdx N i = 0 := by
  unfold gdIdx; simp [hi]

theorem gdRad_zero (N : ℕ) (i : Fin N) (hi : (i : ℕ) = 0) :
    gdRad N i = 1 / (4 * (N : ℝ)) := by
  unfold gdRad; simp [hi]

theorem gdRad_one (N : ℕ) (i : Fin N) (hi : (i : ℕ) = 1) :
    gdRad N i = 2 * (1 / (4 * (N : ℝ))) := by
  unfold gdRad; simp [hi]

theorem gd_domain_measurable (g : Geometry) : MeasurableSet (positionDomain g) := by
  cases g with
  | torus => exact (geometry_facts).1
  | trap ω => exact MeasurableSet.univ

theorem gd_restrict_indicator (B D : Set Pos) (hB : MeasurableSet B) (hBD : B ⊆ D)
    (h : Pos → ENNReal) :
    ∫⁻ x in D, B.indicator h x = ∫⁻ x in B, h x := by
  rw [lintegral_indicator hB, Measure.restrict_restrict hB, Set.inter_eq_left.mpr hBD]

/-- Translation of the radial divergence: `∫_{ball x0 a} |x0 - x|^{-3} dx = ∞`. -/
theorem gd_translate (x0 : Pos) (a : ℝ) (ha : 0 < a) :
    ∫⁻ x in Metric.ball x0 a, ENNReal.ofReal (‖x0 - x‖ ^ (-3 : ℝ)) = ⊤ := by
  have hmp := (volume : Measure Pos).measurePreserving_sub_left x0
  have hpre : (fun y : Pos => x0 - y) ⁻¹' Metric.ball (0 : Pos) a = Metric.ball x0 a := by
    ext y
    rw [Set.mem_preimage, Metric.mem_ball, Metric.mem_ball, dist_eq_norm, dist_eq_norm, sub_zero,
      norm_sub_rev]
  have key := hmp.setLIntegral_comp_preimage (μ := volume) (ν := volume)
    (s := Metric.ball (0 : Pos) a) measurableSet_ball
    (f := fun y : Pos => ENNReal.ofReal (‖y‖ ^ (-3 : ℝ))) (by fun_prop)
  rw [hpre] at key
  rw [← gd_radial_divergence a ha]
  exact key

/-- Product set of a particle box in phase space. -/
theorem gdPhaseBox_eq (g : Geometry) (N : ℕ) (i : Fin N) :
    gdPhaseBox g N i = (Subtype.val ⁻¹' gdBall N i : Set (Position g)) ×ˢ Metric.ball (0 : Pos) 1 := by
  ext z
  simp [gdPhaseBox, Metric.mem_ball, dist_zero_right]

theorem gdPosMeasure_ball (g : Geometry) (N : ℕ) (hN : 2 ≤ N) (i : Fin N) :
    positionMeasure g (Subtype.val ⁻¹' gdBall N i : Set (Position g)) = volume (gdBall N i) := by
  rw [positionMeasure, (GreenProofs.ga_measurable g).2.2.comap_apply, Subtype.image_preimage_coe]
  congr 1
  exact Set.inter_eq_right.mpr (gdBall_sub_domain g N hN i)

theorem gdPhaseMeasure_box (g : Geometry) (N : ℕ) (hN : 2 ≤ N) (i : Fin N) :
    phaseMeasure g (gdPhaseBox g N i) = volume (gdBall N i) * volume (Metric.ball (0 : Pos) 1) := by
  have : SigmaFinite (positionMeasure g) := by unfold positionMeasure; infer_instance
  rw [gdPhaseBox_eq, phaseMeasure, Measure.prod_prod, gdPosMeasure_ball g N hN i]

theorem gdPhaseMeasure_box_ne (g : Geometry) (N : ℕ) (hN : 2 ≤ N) (i : Fin N) :
    phaseMeasure g (gdPhaseBox g N i) ≠ 0 := by
  rw [gdPhaseMeasure_box g N hN i]
  refine mul_ne_zero ?_ ?_
  · exact (Metric.measure_ball_pos volume _ (gdRad_pos N hN i)).ne'
  · exact (Metric.measure_ball_pos volume (0 : Pos) one_pos).ne'

theorem gdPhaseBox_measurable (g : Geometry) (N : ℕ) (i : Fin N) :
    MeasurableSet (gdPhaseBox g N i) := by
  rw [gdPhaseBox_eq]
  exact MeasurableSet.prod (measurableSet_ball.preimage (GreenProofs.ga_measurable g).2.2.measurable)
    measurableSet_ball

/-- The pair weight `|v|^{-3}` restricted to `|v| ≤ a`. -/
noncomputable def gdPairFun (a : ℝ) (v : Pos) : ℝ≥0∞ :=
  {v : Pos | ‖v‖ ≤ a}.indicator (fun v => ENNReal.ofReal (‖v‖ ^ (-3 : ℝ))) v

/-- Pair factor of the lower bound: particle `0` in its box, particle `1` in the pair box, and the
pair weight. -/
noncomputable def gdPairF (g : Geometry) (m : ℕ) (a : ℝ) (z0 z1 : Phase g) : ℝ≥0∞ :=
  (gdPhaseBox g (m + 2) 0).indicator 1 z0 * (gdPhaseBox g (m + 2) 1).indicator 1 z1 *
    gdPairFun a (z0.1.val - z1.1.val)

/-- Rest factor of the lower bound: particles `2, …, m+1` in their boxes. -/
noncomputable def gdRestW (g : Geometry) (m : ℕ) (w : Fin m → Phase g) : ℝ≥0∞ :=
  (Set.pi Set.univ fun k : Fin m => gdPhaseBox g (m + 2) k.succ.succ).indicator 1 w

theorem gd_inner_top (g : Geometry) (m : ℕ) (a : ℝ) (ha : 0 < a)
    (ha' : a ≤ 1 / (4 * ((m + 2 : ℕ) : ℝ))) (z0 : Phase g) (hz0 : z0 ∈ gdPhaseBox g (m + 2) 0) :
    ∫⁻ z1, gdPairF g m a z0 z1 ∂(phaseMeasure g) = ⊤ := by
  have hN2 : 2 ≤ m + 2 := by omega
  have hz0' : z0.1.val ∈ gdBall (m + 2) 0 ∧ ‖z0.2‖ < 1 := hz0
  -- the pair region: `z1.1 ∈ ball(x0, a)`, `|z1.2| < 1`
  have hballz1 : Metric.ball z0.1.val a ⊆ gdBall (m + 2) 1 := by
    intro x hx
    have hx0 : dist z0.1.val (gdCen (m + 2) (gdIdx (m + 2) 0)) < gdRad (m + 2) 0 := hz0'.1
    have hxa : dist x z0.1.val < a := hx
    rw [gdIdx_zero (m + 2) 0 (Fin.val_zero _), gdRad_zero (m + 2) 0 (Fin.val_zero _)] at hx0
    have hxc := dist_triangle x z0.1.val (gdCen (m + 2) 0)
    show x ∈ Metric.ball (gdCen (m + 2) (gdIdx (m + 2) 1)) (gdRad (m + 2) 1)
    rw [gdIdx_one (m + 2) 1 (Fin.val_one _), gdRad_one (m + 2) 1 (Fin.val_one _)]
    rw [Metric.mem_ball]
    linarith
  -- the indicator of the pair region is a lower bound of the pair factor
  set T : Set (Phase g) := (Subtype.val ⁻¹' Metric.ball z0.1.val a : Set (Position g)) ×ˢ
    Metric.ball (0 : Pos) 1 with hT
  set F : Phase g → ℝ≥0∞ := fun z => ENNReal.ofReal (‖z0.1.val - z.1.val‖ ^ (-3 : ℝ)) with hF
  have hlow : ∀ z1 : Phase g, T.indicator F z1 ≤ gdPairF g m a z0 z1 := by
    intro z1
    by_cases hz1 : z1 ∈ T
    · have h1 : z1.1.val ∈ Metric.ball z0.1.val a := hz1.1
      have h2 : ‖z1.2‖ < 1 := by
        have := hz1.2
        rwa [Metric.mem_ball, dist_zero_right] at this
      have hbox1 : z1 ∈ gdPhaseBox g (m + 2) 1 := ⟨hballz1 h1, h2⟩
      rw [Set.indicator_of_mem hz1]
      unfold gdPairF
      simp only [Set.indicator_of_mem hz0, Set.indicator_of_mem hbox1, Pi.one_apply, one_mul]
      unfold gdPairFun
      have hnorm : ‖z0.1.val - z1.1.val‖ ≤ a := by
        have : dist z1.1.val z0.1.val < a := h1
        rw [dist_eq_norm, norm_sub_rev] at this
        exact this.le
      rw [Set.indicator_of_mem (show z0.1.val - z1.1.val ∈ {v : Pos | ‖v‖ ≤ a} from hnorm)]
    · rw [Set.indicator_of_notMem hz1]
      exact zero_le
  have hfac : ∀ z1 : Phase g, T.indicator F z1 =
      (Subtype.val ⁻¹' Metric.ball z0.1.val a : Set (Position g)).indicator
        (fun x : Position g => ENNReal.ofReal (‖z0.1.val - x.val‖ ^ (-3 : ℝ))) z1.1 *
        (Metric.ball (0 : Pos) 1).indicator 1 z1.2 := by
    intro z1
    by_cases h1 : z1.1 ∈ (Subtype.val ⁻¹' Metric.ball z0.1.val a : Set (Position g)) <;>
      by_cases h2 : z1.2 ∈ Metric.ball (0 : Pos) 1
    · rw [Set.indicator_of_mem (show z1 ∈ T from ⟨h1, h2⟩), Set.indicator_of_mem h1,
        Set.indicator_of_mem h2, Pi.one_apply, mul_one]
    · rw [Set.indicator_of_notMem (show z1 ∉ T from fun h => h2 h.2),
        Set.indicator_of_notMem h2, mul_zero]
    · rw [Set.indicator_of_notMem (show z1 ∉ T from fun h => h1 h.1),
        Set.indicator_of_notMem h1, zero_mul]
    · rw [Set.indicator_of_notMem (show z1 ∉ T from fun h => h1 h.1),
        Set.indicator_of_notMem h1, zero_mul]
  have hfun : ∀ x : Position g,
      (Subtype.val ⁻¹' Metric.ball z0.1.val a : Set (Position g)).indicator
        (fun x : Position g => ENNReal.ofReal (‖z0.1.val - x.val‖ ^ (-3 : ℝ))) x =
      (Metric.ball z0.1.val a).indicator
        (fun y : Pos => ENNReal.ofReal (‖z0.1.val - y‖ ^ (-3 : ℝ))) x.val := by
    intro x
    by_cases h1 : x.val ∈ Metric.ball z0.1.val a
    · rw [Set.indicator_of_mem (show x ∈ (Subtype.val ⁻¹' Metric.ball z0.1.val a : Set (Position g)) from h1),
        Set.indicator_of_mem h1]
    · rw [Set.indicator_of_notMem (show x ∉ (Subtype.val ⁻¹' Metric.ball z0.1.val a : Set (Position g)) from h1),
        Set.indicator_of_notMem h1]
  have hmeasP : Measurable (fun x : Position g => ENNReal.ofReal (‖z0.1.val - x.val‖ ^ (-3 : ℝ))) := by
    fun_prop
  have hint : ∫⁻ z1, T.indicator F z1 ∂(phaseMeasure g) = ⊤ := by
    rw [lintegral_congr hfac, phaseMeasure]
    rw [lintegral_prod_mul (f := fun x : Position g =>
        (Subtype.val ⁻¹' Metric.ball z0.1.val a : Set (Position g)).indicator
          (fun x : Position g => ENNReal.ofReal (‖z0.1.val - x.val‖ ^ (-3 : ℝ))) x)
        (g := fun v : Pos => (Metric.ball (0 : Pos) 1).indicator 1 v)
        ((hmeasP.indicator (measurableSet_ball.preimage (GreenProofs.ga_measurable g).2.2.measurable)).aemeasurable)
        ((measurable_const.indicator measurableSet_ball).aemeasurable)]
    have hv : ∫⁻ v : Pos, (Metric.ball (0 : Pos) 1).indicator 1 v = volume (Metric.ball (0 : Pos) 1) :=
      lintegral_indicator_one measurableSet_ball
    have hx : ∫⁻ x : Position g,
        (Subtype.val ⁻¹' Metric.ball z0.1.val a : Set (Position g)).indicator
          (fun x : Position g => ENNReal.ofReal (‖z0.1.val - x.val‖ ^ (-3 : ℝ))) x
          ∂(positionMeasure g) = ⊤ := by
      rw [lintegral_congr hfun, positionMeasure,
        lintegral_subtype_comap (gd_domain_measurable g)
          ((Metric.ball z0.1.val a).indicator
            (fun y : Pos => ENNReal.ofReal (‖z0.1.val - y‖ ^ (-3 : ℝ))))]
      rw [gd_restrict_indicator _ _ measurableSet_ball (fun x hx => gdBall_sub_domain g (m + 2) hN2 1 (hballz1 hx))]
      exact gd_translate z0.1.val a ha
    rw [hx, hv, ENNReal.top_mul (Metric.measure_ball_pos volume _ one_pos).ne']
  have hmono : ∫⁻ z1, T.indicator F z1 ∂(phaseMeasure g) ≤
      ∫⁻ z1, gdPairF g m a z0 z1 ∂(phaseMeasure g) := lintegral_mono hlow
  rw [hint] at hmono
  exact top_le_iff.mp hmono

/-! ### Splitting off particles `0`, `1` and the rest -/

theorem gd_rest_pos (g : Geometry) (m : ℕ) (hN2 : 2 ≤ m + 2) :
    ∫⁻ w, gdRestW g m w ∂(Measure.pi fun _ : Fin m => phaseMeasure g) ≠ 0 := by
  have : SigmaFinite (phaseMeasure g) := by unfold phaseMeasure positionMeasure; infer_instance
  unfold gdRestW
  rw [lintegral_indicator_one (MeasurableSet.univ_pi fun k => gdPhaseBox_measurable g (m + 2) _),
    Measure.pi_pi]
  exact Finset.prod_ne_zero_iff.mpr fun k _ => gdPhaseMeasure_box_ne g (m + 2) hN2 _


/-- `Z ↦ (Z 0, (Z 1, (Z k+2)_k))`. -/
noncomputable def gdSplit (g : Geometry) (m : ℕ) :
    (Fin (m + 2) → Phase g) ≃ᵐ Phase g × (Phase g × (Fin m → Phase g)) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => Phase g) 0).trans
    (MeasurableEquiv.prodCongr (MeasurableEquiv.refl (Phase g))
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Phase g) 0))

theorem gdSplit_apply (g : Geometry) (m : ℕ) (Z : Fin (m + 2) → Phase g) :
    gdSplit g m Z = (Z 0, (Z 1, fun k => Z k.succ.succ)) := by
  rfl

theorem gdSplit_mp (g : Geometry) (m : ℕ) :
    MeasurePreserving (gdSplit g m) (Measure.pi fun _ : Fin (m + 2) => phaseMeasure g)
      ((phaseMeasure g).prod ((phaseMeasure g).prod (Measure.pi fun _ : Fin m => phaseMeasure g))) := by
  have : SigmaFinite (phaseMeasure g) := by unfold phaseMeasure positionMeasure; infer_instance
  have h1 := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 2) => phaseMeasure g) 0
  have h2 := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => phaseMeasure g) 0
  exact ((MeasurePreserving.id (phaseMeasure g)).prod h2).comp h1

theorem gdRestW_measurable (g : Geometry) (m : ℕ) : Measurable (gdRestW g m) := by
  unfold gdRestW
  refine measurable_const.indicator (MeasurableSet.univ_pi fun k => ?_)
  exact gdPhaseBox_measurable g (m + 2) _

theorem gdPairF_measurable (g : Geometry) (m : ℕ) (a : ℝ) :
    Measurable (fun p : Phase g × Phase g => gdPairF g m a p.1 p.2) := by
  have hval : Measurable (fun z : Phase g => z.1.val) :=
    (GreenProofs.ga_measurable g).2.2.measurable.comp measurable_fst
  have hb0 : Measurable (fun p : Phase g × Phase g => (gdPhaseBox g (m + 2) 0).indicator (1 : Phase g → ℝ≥0∞) p.1) :=
    measurable_const.indicator (gdPhaseBox_measurable g (m + 2) 0) |>.comp measurable_fst
  have hb1 : Measurable (fun p : Phase g × Phase g => (gdPhaseBox g (m + 2) 1).indicator (1 : Phase g → ℝ≥0∞) p.2) :=
    (measurable_const.indicator (gdPhaseBox_measurable g (m + 2) 1)).comp measurable_snd
  have hpf : Measurable (gdPairFun a) := by
    unfold gdPairFun
    exact (by fun_prop : Measurable fun v : Pos => ENNReal.ofReal (‖v‖ ^ (-3 : ℝ))).indicator
      (measurableSet_le measurable_norm measurable_const)
  have hdiff : Measurable (fun p : Phase g × Phase g => p.1.1.val - p.2.1.val) :=
    ((GreenProofs.ga_measurable g).2.2.measurable.comp (measurable_fst.comp measurable_fst)).sub
      ((GreenProofs.ga_measurable g).2.2.measurable.comp (measurable_fst.comp measurable_snd))
  unfold gdPairF
  exact (hb0.mul hb1).mul (hpf.comp hdiff)

/-- Lower bound: `∫ ofReal cs · pair · rest = ⊤`. -/
theorem gd_main_top (g : Geometry) (m : ℕ) (a cs : ℝ) (ha : 0 < a)
    (ha' : a ≤ 1 / (4 * ((m + 2 : ℕ) : ℝ))) (hcs : 0 < cs) :
    ∫⁻ Z : Config g (m + 2), ENNReal.ofReal cs *
      (gdPairF g m a (Z 0) (Z 1) * gdRestW g m (fun k => Z k.succ.succ))
      ∂(configMeasure g (m + 2)) = ⊤ := by
  have hN2 : 2 ≤ m + 2 := by omega
  have : SigmaFinite (phaseMeasure g) := by unfold phaseMeasure positionMeasure; infer_instance
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hR0 : ∫⁻ w, gdRestW g m w ∂(Measure.pi fun _ : Fin m => phaseMeasure g) ≠ 0 :=
    gd_rest_pos g m hN2
  set f : Phase g × (Phase g × (Fin m → Phase g)) → ℝ≥0∞ :=
    fun y => gdPairF g m a y.1 y.2.1 * gdRestW g m y.2.2 with hf
  have hfm : Measurable f := by
    have h1 : Measurable (fun y : Phase g × (Phase g × (Fin m → Phase g)) => (y.1, y.2.1)) :=
      measurable_fst.prodMk (measurable_fst.comp measurable_snd)
    exact ((gdPairF_measurable g m a).comp h1).mul ((gdRestW_measurable g m).comp (measurable_snd.comp measurable_snd))
  have hcongr : ∫⁻ Z : Config g (m + 2), gdPairF g m a (Z 0) (Z 1) * gdRestW g m (fun k => Z k.succ.succ)
      ∂(configMeasure g (m + 2)) = ∫⁻ y, f y ∂((phaseMeasure g).prod ((phaseMeasure g).prod
        (Measure.pi fun _ : Fin m => phaseMeasure g))) := by
    rw [← (gdSplit_mp g m).lintegral_comp_emb (gdSplit g m).measurableEmbedding f]
    congr 1
  have hpair_meas : ∀ z0 : Phase g, Measurable (fun z1 : Phase g => gdPairF g m a z0 z1) := by
    intro z0
    have hmk : Measurable (fun z1 : Phase g => (z0, z1)) := measurable_const.prodMk measurable_id
    have h := (gdPairF_measurable g m a).comp hmk
    exact h
  have hinner : ∀ z0 : Phase g, ∫⁻ q, f (z0, q) ∂((phaseMeasure g).prod
      (Measure.pi fun _ : Fin m => phaseMeasure g)) =
      (∫⁻ z1, gdPairF g m a z0 z1 ∂(phaseMeasure g)) *
        ∫⁻ w, gdRestW g m w ∂(Measure.pi fun _ : Fin m => phaseMeasure g) := by
    intro z0
    have hmk2 : Measurable (fun q : Phase g × (Fin m → Phase g) => (z0, q)) :=
      measurable_const.prodMk measurable_id
    rw [lintegral_prod (fun q => f (z0, q)) (hfm.comp hmk2).aemeasurable]
    rw [← lintegral_mul_const _ (hpair_meas z0)]
    refine lintegral_congr fun z1 => ?_
    exact lintegral_const_mul (gdPairF g m a z0 z1) (gdRestW_measurable g m)
  rw [hcongr, lintegral_prod f hfm.aemeasurable]
  simp only [hinner]
  have hbox := gdPhaseMeasure_box_ne g (m + 2) hN2 0
  have htop : ∫⁻ z0, (∫⁻ z1, gdPairF g m a z0 z1 ∂(phaseMeasure g)) *
      ∫⁻ w, gdRestW g m w ∂(Measure.pi fun _ : Fin m => phaseMeasure g) ∂(phaseMeasure g) = ⊤ := by
    have hL : ∫⁻ z0, (gdPhaseBox g (m + 2) 0).indicator (fun _ => (⊤ : ℝ≥0∞)) z0 ∂(phaseMeasure g) ≤
        ∫⁻ z0, (∫⁻ z1, gdPairF g m a z0 z1 ∂(phaseMeasure g)) *
          ∫⁻ w, gdRestW g m w ∂(Measure.pi fun _ : Fin m => phaseMeasure g) ∂(phaseMeasure g) := by
      refine lintegral_mono fun z0 => ?_
      by_cases hz0 : z0 ∈ gdPhaseBox g (m + 2) 0
      · rw [Set.indicator_of_mem hz0, gd_inner_top g m a ha ha' z0 hz0, ENNReal.top_mul hR0]
      · rw [Set.indicator_of_notMem hz0]
        exact zero_le
    rw [lintegral_indicator_const (gdPhaseBox_measurable g (m + 2) 0), ENNReal.top_mul hbox] at hL
    exact top_le_iff.mp hL
  rw [htop]
  exact ENNReal.mul_top (ENNReal.ofReal_pos.mpr hcs).ne'

/-- T10a: for attraction, `∫ e^{-βℋ} = ∞` over `configMeasure g N`, for `N ≥ 2`. -/
theorem attractive_gibbs_diverges_proof (g : Geometry) (hg : ValidGeometry g) (β : ℝ) (hβ : 0 < β)
    (N : ℕ) (hN : 2 ≤ N) :
    ∫⁻ Z, ENNReal.ofReal (Real.exp (-β * hamiltonian g .attract Z)) ∂configMeasure g N = ⊤ := by
  obtain ⟨m, rfl⟩ : ∃ m, N = m + 2 := ⟨N - 2, by omega⟩
  obtain ⟨a, cs, ha, ha', hcs, hpt⟩ := gd_pointwise g hg β hβ m
  have hle : ∫⁻ Z, ENNReal.ofReal cs *
        (gdPairF g m a (Z 0) (Z 1) * gdRestW g m (fun k => Z k.succ.succ))
        ∂(configMeasure g (m + 2)) ≤
      ∫⁻ Z, ENNReal.ofReal (Real.exp (-β * hamiltonian g .attract Z)) ∂(configMeasure g (m + 2)) := by
    refine lintegral_mono fun Z => ?_
    by_cases hbox : ∀ i : Fin (m + 2), Z i ∈ gdPhaseBox g (m + 2) i
    · have hr : gdRestW g m (fun k => Z k.succ.succ) = 1 := by
        have hmem : (fun k : Fin m => Z k.succ.succ) ∈
            Set.pi Set.univ (fun k : Fin m => gdPhaseBox g (m + 2) k.succ.succ) :=
          Set.mem_univ_pi.mpr fun k => hbox k.succ.succ
        unfold gdRestW
        rw [Set.indicator_of_mem hmem, Pi.one_apply]
      have hb0 : (gdPhaseBox g (m + 2) 0).indicator (1 : Phase g → ℝ≥0∞) (Z 0) = 1 := by
        have hm0 : Z 0 ∈ gdPhaseBox g (m + 2) 0 := hbox 0
        rw [Set.indicator_of_mem hm0, Pi.one_apply]
      have hb1 : (gdPhaseBox g (m + 2) 1).indicator (1 : Phase g → ℝ≥0∞) (Z 1) = 1 := by
        have hm1 : Z 1 ∈ gdPhaseBox g (m + 2) 1 := hbox 1
        rw [Set.indicator_of_mem hm1, Pi.one_apply]
      unfold gdPairF
      rw [hr, hb0, hb1, one_mul, one_mul, mul_one]
      unfold gdPairFun
      by_cases hv : ‖(Z 0).1.val - (Z 1).1.val‖ ≤ a
      · rw [Set.indicator_of_mem (show (Z 0).1.val - (Z 1).1.val ∈ {v : Pos | ‖v‖ ≤ a} from hv)]
        rcases (norm_nonneg ((Z 0).1.val - (Z 1).1.val)).eq_or_lt with h0 | hpos
        · rw [← h0, Real.zero_rpow (by norm_num), ENNReal.ofReal_zero, mul_zero]
          exact zero_le
        · rw [← ENNReal.ofReal_mul hcs.le]
          exact ENNReal.ofReal_le_ofReal (hpt Z hbox _ rfl hpos hv)
      · rw [Set.indicator_of_notMem (show (Z 0).1.val - (Z 1).1.val ∉ {v : Pos | ‖v‖ ≤ a} from hv),
          mul_zero]
        exact zero_le
    · have hz : gdPairF g m a (Z 0) (Z 1) * gdRestW g m (fun k => Z k.succ.succ) = 0 := by
        by_cases hA : Z 0 ∈ gdPhaseBox g (m + 2) 0
        · by_cases hB : Z 1 ∈ gdPhaseBox g (m + 2) 1
          · have hR : ¬ ∀ k : Fin m, Z k.succ.succ ∈ gdPhaseBox g (m + 2) k.succ.succ := fun h =>
              hbox (by
                intro i
                match i with
                | ⟨0, _⟩ => exact hA
                | ⟨1, _⟩ => exact hB
                | ⟨j + 2, hj⟩ => exact h ⟨j, by omega⟩)
            unfold gdRestW
            rw [Set.indicator_of_notMem (fun hm => hR (Set.mem_univ_pi.mp hm)), mul_zero]
          · unfold gdPairF
            simp [hB]
        · unfold gdPairF
          simp [hA]
      rw [hz, mul_zero]
      exact zero_le
  rw [gd_main_top g m a cs ha ha' hcs] at hle
  exact top_le_iff.mp hle

end ThermalChaos.FinalProofs
