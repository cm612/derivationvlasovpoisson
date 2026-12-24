module

public import ChaosF.Section3.Proofs.GvFinalFlow
public import ChaosF.Section3.Proofs.GvTreeBound
public import ChaosF.Section3.Proofs.GvLinkCover

/-! # Part F, Section 3: the tree bound for the visit sets (helper of `group_visit_mean`)

Positivity of the test parameters, the real inequality of the exponents, the tree bound `gm_tree_bound` with its
ENNReal bookkeeping, the near-freeness of the tree vertices for the flows `E`, and the closedness of the two visit
sets. -/

@[expose] public section

open MeasureTheory Set Classical Filter Topology
open scoped ENNReal NNReal

namespace ChaosF.Proofs

open ChaosF S3 VisitTest

/-- The parameters of an admissible test are positive. -/
lemma gz_ok_pos (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (N m : ℕ) (hN : 2 ≤ N) (τ : VisitTest)
    (hτ : τ.Ok φ t₀ N m) : 0 < τ.B ∧ 0 < τ.U ∧ 0 < τ.len := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hlo : (0 : ℝ) < (N : ℝ) ^ (-(m : ℝ)) := Real.rpow_pos_of_pos hN0 _
  have hB := hτ.poly τ.B (by simp)
  have hU := hτ.poly τ.U (by simp)
  have hB0 : 0 < τ.B := lt_of_lt_of_le hlo hB.1
  have hU0 : 0 < τ.U := lt_of_lt_of_le hlo hU.1
  have hq : 0 < τ.B / τ.U := div_pos hB0 hU0
  exact ⟨hB0, hU0, lt_of_lt_of_le hq hτ.mesh⟩

/-- The mean of two visits is nonnegative. -/
lemma gz_mean2_nonneg (D' : ℝ) (hD : 0 < D') (τ τ' : VisitTest) (h1 : 0 ≤ τ.len) (h2 : 0 ≤ τ'.len)
    (hU : 0 ≤ τ.U) (hU' : 0 ≤ τ'.U) : 0 ≤ τ.mean₂ D' τ' := by
  unfold VisitTest.mean₂
  exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg h1 h2) hU) hU')
    (sq_nonneg τ.B)) (sq_nonneg τ'.B)) (pow_nonneg hD.le 3)

/-- The exponent identity of the tree bound: `N^{n+1} (N^{-1-2/50})^n = N N^{-n/25}`, and `N^{-n/25} ≤ N^{-n/50}`. -/
lemma gz_real_ineq (N Cf Cn X C0 CL : ℝ) (n : ℕ) (hN : 1 ≤ N) (hCf : 0 ≤ Cf) (hCn : 0 ≤ Cn) (hX : 0 ≤ X)
    (hC0 : 0 ≤ C0) (hCL : 0 ≤ CL) :
    N ^ (n + 1) * (Cf ^ (n + 1) * (Cn * X * (C0 * (CL * N ^ (-1 - 2 * (1 / 50 : ℝ)))) ^ n))
      ≤ Cf ^ (n + 1) * Cn * (C0 * CL) ^ n * X * N * N ^ (-(1 / 50 : ℝ) * (n : ℝ)) := by
  have hN0 : (0 : ℝ) < N := by linarith
  have key1 : (C0 * (CL * N ^ (-1 - 2 * (1 / 50 : ℝ)))) ^ n
      = (C0 * CL) ^ n * (N ^ (-1 - 2 * (1 / 50 : ℝ))) ^ n := by
    rw [show C0 * (CL * N ^ (-1 - 2 * (1 / 50 : ℝ))) = (C0 * CL) * N ^ (-1 - 2 * (1 / 50 : ℝ)) by ring,
      mul_pow]
  have key2 : (N ^ (-1 - 2 * (1 / 50 : ℝ))) ^ n = N ^ ((-1 - 2 * (1 / 50 : ℝ)) * (n : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
  have key3 : N ^ (n + 1) * N ^ ((-1 - 2 * (1 / 50 : ℝ)) * (n : ℝ)) = N * N ^ (-(1 / 25 : ℝ) * (n : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hN0,
      show ((n + 1 : ℕ) : ℝ) + (-1 - 2 * (1 / 50 : ℝ)) * (n : ℝ) = 1 + (-(1 / 25 : ℝ) * (n : ℝ)) by
        push_cast; ring,
      Real.rpow_add hN0, Real.rpow_one]
  have hL : N ^ (n + 1) * (Cf ^ (n + 1) * (Cn * X * (C0 * (CL * N ^ (-1 - 2 * (1 / 50 : ℝ)))) ^ n))
      = (Cf ^ (n + 1) * Cn * X * (C0 * CL) ^ n) * (N ^ (n + 1) * (N ^ (-1 - 2 * (1 / 50 : ℝ))) ^ n) := by
    rw [key1]; ring
  have hmono : N ^ (-(1 / 25 : ℝ) * (n : ℝ)) ≤ N ^ (-(1 / 50 : ℝ) * (n : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hN (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
  have hK : 0 ≤ Cf ^ (n + 1) * Cn * X * (C0 * CL) ^ n * N :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hCf _) hCn) hX)
      (pow_nonneg (mul_nonneg hC0 hCL) _)) hN0.le
  rw [hL, key2, key3]
  calc (Cf ^ (n + 1) * Cn * X * (C0 * CL) ^ n) * (N * N ^ (-(1 / 25 : ℝ) * (n : ℝ)))
      = (Cf ^ (n + 1) * Cn * X * (C0 * CL) ^ n * N) * N ^ (-(1 / 25 : ℝ) * (n : ℝ)) := by ring
    _ ≤ (Cf ^ (n + 1) * Cn * X * (C0 * CL) ^ n * N) * N ^ (-(1 / 50 : ℝ) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hmono hK
    _ = Cf ^ (n + 1) * Cn * (C0 * CL) ^ n * X * N * N ^ (-(1 / 50 : ℝ) * (n : ℝ)) := by ring

/-- **The tree bound for the flows.** For the flow maps `E` of a cover of the links, the linked tree configurations
inside `Hset` have the measure bound of `gm_tree_bound`, with the fibre bound `M = ofReal (Cn X)` supplied for every
choice of flows `E`. -/
lemma gz_tree_main (T pad Cf cf : ℝ) (f : ℝ → Phase → ℝ) (hf : ChaosData T pad Cf cf f)
    (φ : ℝ → ℝ → Phase → Phase) (hφ : ReferenceFlow T pad f φ) (t₀ : ℝ) (ht₀ : t₀ ∈ Icc 0 T)
    (N : ℕ) (hN : 2 ≤ N) (H₀ : ℝ) (hNpad : 3 * sc eH N < pad) (hNpad2 : 3 * sc eH N ≤ pad / 2)
    (n : ℕ) (parent : Fin n → Fin (n + 1)) (hpar : ∀ u : Fin n, (parent u).val < u.val + 1)
    (Cn X : ℝ) (hCn : 0 ≤ Cn) (hX : 0 ≤ X) (CL : ℝ) (hCL : 0 ≤ CL)
    (ι : Type) [Fintype ι] (s ρ₁ ρ₂ : ι → ℝ) (hs : ∀ k, s k ∈ Icc 0 (3 * sc eH N))
    (hρ₁ : ∀ k, 0 ≤ ρ₁ k) (hρ₂ : ∀ k, 0 ≤ ρ₂ k)
    (hcov : ∀ z z' : Phase, Linked φ N t₀ z z' →
      ∃ k, ref φ t₀ (s k) z - ref φ t₀ (s k) z' ∈ Metric.closedBall (0 : Pos) (ρ₁ k) ×ˢ Metric.closedBall (0 : Pos) (ρ₂ k))
    (hσ : ∑ k, ρ₁ k ^ 3 * ρ₂ k ^ 3 ≤ CL * (N : ℝ) ^ (-1 - 2 * (1 / 50 : ℝ)))
    (Hset : Set (Fin (n + 1) → Phase)) (hH : MeasurableSet Hset)
    (hM : ∀ E : ι → (Phase ≃ᵐ Phase), (∀ k, ⇑(E k) = φ (t₀ + s k) t₀) → ∀ κ : Fin n → ι, ∀ w : Fin n → Phase,
      volume {z : Phase | gmTree n (fun u => E (κ u)) parent (z, w) ∈ Hset} ≤ ENNReal.ofReal (Cn * X)) :
    ENNReal.ofReal (N : ℝ) ^ (n + 1) * Measure.pi (fun _ : Fin (n + 1) => RepulsiveChaos.markLaw f t₀)
        {y | (∀ u : Fin n, Linked φ N t₀ (y (parent u)) (y u.succ)) ∧ y ∈ Hset}
      ≤ ENNReal.ofReal (Cf ^ (n + 1) * Cn * (sp_C0 ^ 2 * CL) ^ n * X * (N : ℝ) * (N : ℝ) ^ (-(1 / 50 : ℝ) * (n : ℝ))) := by
  have hpad : 0 < pad := hf.pad_pos
  have hCf : 0 ≤ Cf := hf.C_pos.le
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN0 : (0 : ℝ) < N := by linarith
  have hH0 : 0 < sc eH N := Real.rpow_pos_of_pos hN0 _
  have hw0 : t₀ ∈ paddedWindow T pad := ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
  obtain ⟨E, hE, hEm⟩ := gz_flows_exist T pad Cf cf f hf φ hφ t₀ ht₀ ι s (sc eH N) hs hNpad2
  have hpi := gm_tree_bound T pad Cf cf f hf φ t₀ ht₀ N n parent hpar ι s ρ₁ ρ₂ hρ₁ hρ₂ hcov
    (CL * (N : ℝ) ^ (-1 - 2 * (1 / 50 : ℝ))) hσ E (fun k => hE k) hEm Hset hH (ENNReal.ofReal (Cn * X))
    (fun κ w => hM E hE κ w)
  set σ : ℝ := CL * (N : ℝ) ^ (-1 - 2 * (1 / 50 : ℝ)) with hσdef
  have hσ0 : 0 ≤ σ := mul_nonneg hCL (Real.rpow_nonneg hN0.le _)
  have hA : 0 ≤ sp_C0 ^ 2 := sq_nonneg _
  have hB : 0 ≤ Cn * X := mul_nonneg hCn hX
  have e1 : ENNReal.ofReal (sp_C0 ^ 2) * ENNReal.ofReal σ = ENNReal.ofReal (sp_C0 ^ 2 * σ) :=
    (ENNReal.ofReal_mul hA).symm
  have e2 : ENNReal.ofReal (sp_C0 ^ 2 * σ) ^ n = ENNReal.ofReal ((sp_C0 ^ 2 * σ) ^ n) :=
    (ENNReal.ofReal_pow (mul_nonneg hA hσ0) n).symm
  have e3 : ENNReal.ofReal (Cn * X) * ENNReal.ofReal ((sp_C0 ^ 2 * σ) ^ n)
      = ENNReal.ofReal (Cn * X * (sp_C0 ^ 2 * σ) ^ n) :=
    (ENNReal.ofReal_mul hB).symm
  have e4 : ENNReal.ofReal Cf ^ (n + 1) * ENNReal.ofReal (Cn * X * (sp_C0 ^ 2 * σ) ^ n)
      = ENNReal.ofReal (Cf ^ (n + 1) * (Cn * X * (sp_C0 ^ 2 * σ) ^ n)) := by
    rw [← ENNReal.ofReal_pow hCf]
    exact (ENNReal.ofReal_mul (pow_nonneg hCf _)).symm
  have e5 : ENNReal.ofReal (N : ℝ) ^ (n + 1) * ENNReal.ofReal (Cf ^ (n + 1) * (Cn * X * (sp_C0 ^ 2 * σ) ^ n))
      = ENNReal.ofReal ((N : ℝ) ^ (n + 1) * (Cf ^ (n + 1) * (Cn * X * (sp_C0 ^ 2 * σ) ^ n))) := by
    rw [← ENNReal.ofReal_pow hN0.le]
    exact (ENNReal.ofReal_mul (pow_nonneg hN0.le _)).symm
  have hreal := gz_real_ineq (N : ℝ) Cf Cn X (sp_C0 ^ 2) CL n hN1 hCf hCn hX hA hCL
  calc ENNReal.ofReal (N : ℝ) ^ (n + 1) * Measure.pi (fun _ : Fin (n + 1) => RepulsiveChaos.markLaw f t₀)
        {y | (∀ u : Fin n, Linked φ N t₀ (y (parent u)) (y u.succ)) ∧ y ∈ Hset}
      ≤ ENNReal.ofReal (N : ℝ) ^ (n + 1) * (ENNReal.ofReal Cf ^ (n + 1) *
          (ENNReal.ofReal (Cn * X) * (ENNReal.ofReal (sp_C0 ^ 2) * ENNReal.ofReal σ) ^ n)) :=
        mul_le_mul_of_nonneg_left hpi zero_le
    _ = ENNReal.ofReal ((N : ℝ) ^ (n + 1) * (Cf ^ (n + 1) * (Cn * X * (sp_C0 ^ 2 * σ) ^ n))) := by
        rw [e1, e2, e3, e4, e5]
    _ ≤ ENNReal.ofReal (Cf ^ (n + 1) * Cn * (sp_C0 ^ 2 * CL) ^ n * X * (N : ℝ) *
          (N : ℝ) ^ (-(1 / 50 : ℝ) * (n : ℝ))) := ENNReal.ofReal_le_ofReal hreal

/-- The vertices of the tree for the flows `E κ` are near-free in the root, with the uniform constant `Cu`. -/
lemma gz_fibre (T pad Cf cf : ℝ) (f : ℝ → Phase → ℝ) (hf : ChaosData T pad Cf cf f)
    (φ : ℝ → ℝ → Phase → Phase) (hφ : ReferenceFlow T pad f φ) (t₀ : ℝ) (ht₀ : t₀ ∈ Icc 0 T)
    (N : ℕ) (hNpad : 3 * sc eH N < pad) (H₀ Cfl : ℝ)
    (hflow : ∀ H : ℝ, 0 < H → H ≤ H₀ → ∀ t₀ ∈ Icc 0 T, ∀ u ∈ Icc 0 (3 * H), ∀ u' ∈ Icc 0 (3 * H),
        NearFree H (u' - u) Cfl (fun z => φ (t₀ + u') (t₀ + u) z))
    (hNH : sc eH N ≤ H₀) (hH1 : sc eH N ≤ 1) (hN0 : 0 < sc eH N)
    (n : ℕ) (parent : Fin n → Fin (n + 1)) (hpar : ∀ u : Fin n, (parent u).val < u.val + 1)
    (ι : Type) (s : ι → ℝ) (hs : ∀ k, s k ∈ Icc 0 (3 * sc eH N))
    (Cu : ℝ) (hCu : ∀ (H : ℝ) (Fl : Fin n → (Phase ≃ᵐ Phase)) (s : Fin n → ℝ) (parent : Fin n → Fin (n + 1)),
      0 ≤ H → H ≤ 1 → (∀ u : Fin n, (parent u).val < u.val + 1) → (∀ u, 0 ≤ s u ∧ s u ≤ 3 * H) →
      (∀ u, NearFree H (s u) Cfl (Fl u)) → (∀ u, NearFree H (-(s u)) Cfl (Fl u).symm) →
      ∀ (w : Fin n → Phase) (i : Fin (n + 1)), NearFree H 0 Cu (fun z => gmTree n Fl parent (z, w) i))
    (E : ι → (Phase ≃ᵐ Phase)) (hE : ∀ k, ⇑(E k) = φ (t₀ + s k) t₀) (κ : Fin n → ι) (w : Fin n → Phase)
    (i : Fin (n + 1)) :
    NearFree (sc eH N) 0 Cu (fun z => gmTree n (fun u => E (κ u)) parent (z, w) i) := by
  have hw0 : t₀ ∈ paddedWindow T pad := ⟨by linarith [ht₀.1, hf.pad_pos], by linarith [ht₀.2, hf.pad_pos]⟩
  have hwk : ∀ k, t₀ + s k ∈ paddedWindow T pad := fun k => gz_win T pad t₀ (s k) (sc eH N) ht₀ (hs k) hNpad
  apply hCu (sc eH N) (fun u => E (κ u)) (fun u => s (κ u)) parent hN0.le hH1 hpar (fun u => hs (κ u)) ?_ ?_ w i
  · intro u
    exact (gz_edge_facts T pad Cf cf f hf φ hφ Cfl H₀ hflow (sc eH N) hN0 hNH t₀ ht₀ (s (κ u)) (hs (κ u))
      hw0 (hwk (κ u)) (E (κ u)) (hE (κ u))).1
  · intro u
    exact (gz_edge_facts T pad Cf cf f hf φ hφ Cfl H₀ hflow (sc eH N) hN0 hNH t₀ ht₀ (s (κ u)) (hs (κ u))
      hw0 (hwk (κ u)) (E (κ u)) (hE (κ u))).2

/-- The set of `y` with a two-visit at separation `D'` is closed. -/
lemma gz_hit2_closed {Y : Type*} [TopologicalSpace Y] (T pad : ℝ) (f : ℝ → Phase → ℝ)
    (φ : ℝ → ℝ → Phase → Phase) (hφ : ReferenceFlow T pad f φ) (t₀ : ℝ) (ht₀ : t₀ ∈ Icc 0 T)
    (N m : ℕ) (τ τ' : VisitTest) (hτ : τ.Ok φ t₀ N m) (hτ' : τ'.Ok φ t₀ N m)
    (hNpad : 3 * sc eH N < pad) (hpad : 0 < pad) (K D' : ℝ) (x x' : Y → Phase) (hx : Continuous x)
    (hx' : Continuous x') :
    IsClosed {y : Y | τ.Hit₂ φ t₀ K D' τ' (x y) (x' y)} := by
  have hw0 : t₀ ∈ paddedWindow T pad := ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
  have hI : ∀ u ∈ Icc τ.start (τ.start + τ.len), t₀ + u ∈ paddedWindow T pad := fun u hu =>
    gz_win T pad t₀ u (sc eH N) ht₀ ⟨le_trans hτ.slab.1 hu.1, le_trans hu.2 hτ.slab.2⟩ hNpad
  have hJ : ∀ u ∈ Icc τ'.start (τ'.start + τ'.len), t₀ + u ∈ paddedWindow T pad := fun u hu =>
    gz_win T pad t₀ u (sc eH N) ht₀ ⟨le_trans hτ'.slab.1 hu.1, le_trans hu.2 hτ'.slab.2⟩ hNpad
  have hpI := gz_path_cont T pad f φ hφ t₀ hw0 N m τ hτ hI
  have hpJ := gz_path_cont T pad f φ hφ t₀ hw0 N m τ' hτ' hJ
  have key := gz_hit_closed_two T pad f φ hφ t₀ hw0 (Icc τ.start (τ.start + τ.len))
    (Icc τ'.start (τ'.start + τ'.len)) isCompact_Icc isCompact_Icc hI hJ τ.path τ'.path hpI hpJ x x' hx hx'
    τ.B (K * τ.U) τ'.B (K * τ'.U) D'
  convert key using 1
  ext y
  simp only [VisitTest.Hit₂, VisitTest.Hit, Set.mem_setOf_eq]
  constructor
  · rintro ⟨u, u', hD, ⟨hu, h1, h2⟩, ⟨hu', h3, h4⟩⟩
    exact ⟨u, hu, u', hu', hD, ⟨h1, h2⟩, ⟨h3, h4⟩⟩
  · rintro ⟨u, hu, u', hu', hD, ⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨u, u', hD, ⟨hu, h1, h2⟩, ⟨hu', h3, h4⟩⟩

/-- The set of `y` with a velocity in a ball and a visit is closed. -/
lemma gz_vel_closed {Y : Type*} [TopologicalSpace Y] (T pad : ℝ) (f : ℝ → Phase → ℝ)
    (φ : ℝ → ℝ → Phase → Phase) (hφ : ReferenceFlow T pad f φ) (t₀ : ℝ) (ht₀ : t₀ ∈ Icc 0 T)
    (N m : ℕ) (τ : VisitTest) (hτ : τ.Ok φ t₀ N m)
    (hNpad : 3 * sc eH N < pad) (hpad : 0 < pad) (K : ℝ) (x x' : Y → Phase) (hx : Continuous x)
    (hx' : Continuous x') (v : Pos) (R : ℝ) :
    IsClosed {y : Y | ‖(x y).2 - v‖ ≤ R ∧ ∃ u, τ.Hit φ t₀ K u (x' y)} := by
  have hw0 : t₀ ∈ paddedWindow T pad := ⟨by linarith [ht₀.1], by linarith [ht₀.2]⟩
  have hI : ∀ u ∈ Icc τ.start (τ.start + τ.len), t₀ + u ∈ paddedWindow T pad := fun u hu =>
    gz_win T pad t₀ u (sc eH N) ht₀ ⟨le_trans hτ.slab.1 hu.1, le_trans hu.2 hτ.slab.2⟩ hNpad
  have hpI := gz_path_cont T pad f φ hφ t₀ hw0 N m τ hτ hI
  have hk := gz_hit_closed_one T pad f φ hφ t₀ hw0 (Icc τ.start (τ.start + τ.len)) isCompact_Icc hI
    τ.path hpI x' hx' τ.B (K * τ.U)
  have hc : IsClosed {y : Y | ‖(x y).2 - v‖ ≤ R} := isClosed_le (by fun_prop) continuous_const
  convert hc.inter hk using 1
  ext y
  exact Iff.rfl

end ChaosF.Proofs

end
