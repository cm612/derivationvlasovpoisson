module

public import ChaosF.Section2.Proofs.VirialSoftened
public import ChaosF.Section3.Proofs.CpDefs
public import ChaosF.Section3.Proofs.CpTransB
public import ChaosF.Section3.Proofs.MxBeta
public import ChaosF.Section3.Proofs.MxPack

/-! # Part F, Section 3: `capacity_of`, pointwise estimates (FILE CpCapA, prefix `cp_cap_`)

`cp_cap_be_ge` (a1): a phase point in the box `e` of the slab `[u₀, …)` has weight `≥ exp(-2)`.
`cp_cap_core` (a2): the core force has the bound `C₀ / (ε + |y|)²` uniformly in `ε ∈ (0,1]`.
`cp_cap_point` (a3): the filtered force sum of one labelled phase point is at most a constant times
`cp_Qp` of the single slab `[u₀, t₂)`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

/-- The floor condition `⌊y⌋ = n` gives `|y − (n + 1/2)| ≤ 1/2`. -/
lemma cp_cap_floor_bound (y : ℝ) (n : ℤ) (h : ⌊y⌋ = n) : |y - ((n : ℝ) + 1 / 2)| ≤ 1 / 2 := by
  rw [Int.floor_eq_iff] at h
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]

/-- A vector of the Euclidean space whose coordinates are at most `1/2` has squared norm `≤ 3/4`. -/
lemma cp_cap_norm_sq_le (p : Pos) (h : ∀ c : Fin 3, |p c| ≤ 1 / 2) : ‖p‖ ^ 2 ≤ 3 / 4 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp only [Real.norm_eq_abs, sq_abs]
  nlinarith [sq_abs (p 0), sq_abs (p 1), sq_abs (p 2), abs_nonneg (p 0), abs_nonneg (p 1),
    abs_nonneg (p 2), mul_self_le_mul_self (abs_nonneg (p 0)) h0,
    mul_self_le_mul_self (abs_nonneg (p 1)) h1, mul_self_le_mul_self (abs_nonneg (p 2)) h2]

/-- **a1, box weight.** If the phase point `(x, v)` lies in the unit box `e` of the slab with start
`u₀` (the floors of `((x − (u−u₀) v)/(a w), v/w)` are the coordinates of `e`), then its weight is at
least `exp(-2)`. -/
lemma cp_cap_be_ge {a w u₀ u : ℝ} (_ha : 0 < a) (_hw : 0 < w) (e : cp_Lat) (x v : Pos)
    (hx : ∀ c : Fin 3, ⌊(x c - (u - u₀) * v c) / (a * w)⌋ = e.1 c)
    (hv : ∀ c : Fin 3, ⌊v c / w⌋ = e.2 c) :
    Real.exp (-2) ≤ cp_be a w u₀ u e x v := by
  have hm1 : ∀ c : Fin 3, (mx_pt e).1 c = (e.1 c : ℝ) + 1 / 2 := fun c => by
    simp [mx_pt, mx_lat]
  have hm2 : ∀ c : Fin 3, (mx_pt e).2 c = (e.2 c : ℝ) + 1 / 2 := fun c => by
    simp [mx_pt, mx_lat]
  have hy1 : ∀ c : Fin 3, ((a * w)⁻¹ • (x - (u - u₀) • v)) c =
      (x c - (u - u₀) * v c) / (a * w) := fun c => by
    simp [div_eq_inv_mul]
  have hy2 : ∀ c : Fin 3, (w⁻¹ • v) c = v c / w := fun c => by
    simp [div_eq_inv_mul]
  have h1 : ∀ c : Fin 3, |((a * w)⁻¹ • (x - (u - u₀) • v) - (mx_pt e).1) c| ≤ 1 / 2 := by
    intro c
    rw [PiLp.sub_apply, hy1, hm1]
    exact cp_cap_floor_bound _ _ (hx c)
  have h2 : ∀ c : Fin 3, |((w⁻¹ • v) - (mx_pt e).2) c| ≤ 1 / 2 := by
    intro c
    rw [PiLp.sub_apply, hy2, hm2]
    exact cp_cap_floor_bound _ _ (hv c)
  have n1 := cp_cap_norm_sq_le _ h1
  have n2 := cp_cap_norm_sq_le _ h2
  have key : √(1 + ‖(a * w)⁻¹ • (x - (u - u₀) • v) - (mx_pt e).1‖ ^ 2 +
      ‖w⁻¹ • v - (mx_pt e).2‖ ^ 2) ≤ 2 := by
    rw [Real.sqrt_le_left (by norm_num)]
    nlinarith
  unfold cp_be mx_be
  rw [Prod.fst_sub, Prod.snd_sub]
  exact Real.exp_le_exp.mpr (by linarith)

/-- **a2, core force.** The core force is bounded by `C₀ / (ε + |y|)²` uniformly in `ε ∈ (0, 1]`. -/
theorem cp_cap_core (ζ : ℝ → ℝ) (hζ : Cutoff ζ) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ y : Pos,
      ‖coreForce ζ ε y‖ ≤ C₀ / (ε + ‖y‖) ^ 2 :=
  ⟨8, by norm_num, fun ε hε _ y => coreForce_le_softened_proof ζ hζ hε y⟩

/-- **a3, one labelled point.** The filtered force sum of the phase point `(x, v)` over the boxes
`e ∈ 𝒞` (the force `q ‖coreForce ζ ε (x − X e u)‖` counted when the floors of the box are `e`) is at
most `C₀ e² · cp_Qp` of the single slab `[u₀, t₂)` with `s² = q/ε`. -/
theorem cp_cap_point {ζ : ℝ → ℝ} {ε q s w u₀ a t₂ u C₀ : ℝ} (hε : 0 < ε) (hq : 0 ≤ q)
    (hs : s ^ 2 = q / ε) (hw : 0 < w) (ha : 0 < a) (hC₀ : 0 ≤ C₀)
    (hcore : ∀ y : Pos, ‖coreForce ζ ε y‖ ≤ C₀ / (ε + ‖y‖) ^ 2)
    (𝒞 : Finset cp_Lat) (X : cp_Lat → ℝ → Pos) (x v : Pos) (hu : u ∈ Ico u₀ t₂) :
    ∑ e ∈ 𝒞, (if (∀ c : Fin 3, ⌊(x c - (u - u₀) * v c) / (a * w)⌋ = e.1 c) ∧
        (∀ c : Fin 3, ⌊v c / w⌋ = e.2 c) then q * ‖coreForce ζ ε (x - X e u)‖ else 0) ≤
      C₀ * Real.exp 2 * cp_Qp ε s w {0} (fun _ => u₀) (fun _ => t₂) (fun _ => a)
        (fun _ => 𝒞) (fun _ => X) u x v := by
  have hεq : q = s ^ 2 * ε := by rw [hs]; field_simp
  have hC : 0 ≤ C₀ * s ^ 2 := mul_nonneg hC₀ (sq_nonneg s)
  have hterm : ∀ e ∈ 𝒞, (if (∀ c : Fin 3, ⌊(x c - (u - u₀) * v c) / (a * w)⌋ = e.1 c) ∧
        (∀ c : Fin 3, ⌊v c / w⌋ = e.2 c) then q * ‖coreForce ζ ε (x - X e u)‖ else 0) ≤
      C₀ * Real.exp 2 * (s ^ 2 * (cp_be a w u₀ u e x v / (ε + ‖x - X e u‖))) := by
    intro e _
    have hb0 : 0 ≤ cp_be a w u₀ u e x v := by unfold cp_be; exact (mx_be_pos _).le
    have hr : 0 ≤ ‖x - X e u‖ := norm_nonneg _
    have hpos : 0 < ε + ‖x - X e u‖ := by linarith
    have hrhs : 0 ≤ C₀ * Real.exp 2 * (s ^ 2 * (cp_be a w u₀ u e x v / (ε + ‖x - X e u‖))) := by
      have : 0 ≤ cp_be a w u₀ u e x v / (ε + ‖x - X e u‖) := div_nonneg hb0 hpos.le
      positivity
    split_ifs with hP
    · have hb := cp_cap_be_ge ha hw e x v hP.1 hP.2
      have A1 : q * ‖coreForce ζ ε (x - X e u)‖ ≤ q * (C₀ / (ε + ‖x - X e u‖) ^ 2) :=
        mul_le_mul_of_nonneg_left (hcore _) hq
      have A3 : ε / (ε + ‖x - X e u‖) ^ 2 ≤ 1 / (ε + ‖x - X e u‖) := by
        rw [div_le_div_iff₀ (by positivity) hpos]
        nlinarith
      have A4 : 1 ≤ Real.exp 2 * cp_be a w u₀ u e x v := by
        have := mul_le_mul_of_nonneg_left hb (Real.exp_pos 2).le
        rwa [← Real.exp_add, show (2 : ℝ) + -2 = 0 by norm_num, Real.exp_zero] at this
      have A5 : 1 / (ε + ‖x - X e u‖) ≤
          Real.exp 2 * (cp_be a w u₀ u e x v / (ε + ‖x - X e u‖)) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right A4 hpos.le
      calc q * ‖coreForce ζ ε (x - X e u)‖ ≤ q * (C₀ / (ε + ‖x - X e u‖) ^ 2) := A1
        _ = (C₀ * s ^ 2) * (ε / (ε + ‖x - X e u‖) ^ 2) := by rw [hεq]; ring
        _ ≤ (C₀ * s ^ 2) * (1 / (ε + ‖x - X e u‖)) := mul_le_mul_of_nonneg_left A3 hC
        _ ≤ (C₀ * s ^ 2) * (Real.exp 2 * (cp_be a w u₀ u e x v / (ε + ‖x - X e u‖))) :=
          mul_le_mul_of_nonneg_left A5 hC
        _ = C₀ * Real.exp 2 * (s ^ 2 * (cp_be a w u₀ u e x v / (ε + ‖x - X e u‖))) := by ring
    · exact hrhs
  have hQ : cp_Qp ε s w {0} (fun _ => u₀) (fun _ => t₂) (fun _ => a) (fun _ => 𝒞) (fun _ => X)
      u x v = s ^ 2 * ∑ e ∈ 𝒞, cp_be a w u₀ u e x v / (ε + ‖x - X e u‖) := by
    unfold cp_Qp
    rw [Finset.filter_true_of_mem (fun m hm => by
      rw [Finset.mem_singleton.mp hm]; exact hu)]
    simp
  calc _ ≤ ∑ e ∈ 𝒞, C₀ * Real.exp 2 * (s ^ 2 * (cp_be a w u₀ u e x v / (ε + ‖x - X e u‖))) :=
        Finset.sum_le_sum hterm
    _ = C₀ * Real.exp 2 * (s ^ 2 * ∑ e ∈ 𝒞, cp_be a w u₀ u e x v / (ε + ‖x - X e u‖)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
    _ = _ := by rw [hQ]

end ChaosF.Proofs
