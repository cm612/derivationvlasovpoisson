module

public import ChaosF.Section3.Proofs.GtAllCount
public import ChaosF.Section3.GroupsDefs

/-! # The fields of `gg_all`, from the counting oracle (`GtAllField`)

Each field of `gg_AllTests` is a count of labels of a tube or a ball. A label of such a count hits the
general test of the tube (or of the ball centred at a member), so the count is bounded by the oracle of
`GtAllCount`; the test parameters are checked here. -/

@[expose] public section

open MeasureTheory Set Finset Classical
open scoped ENNReal

namespace ChaosF.Proofs

open ChaosF S3

lemma live_true_mem {N : ℕ} (O : Finset (Fin N)) (j : Fin N) : j ∈ live O (fun _ => True) ↔ j ∉ O := by
  simp [live]

lemma gt_tube_sub {N : ℕ} (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Z : Config N) (O₀ O' : Finset (Fin N))
    (hO : O₀ ⊆ O') (u₁ u₂ w U : ℝ) (z : Phase) :
    tubeCount φ t₀ Z (live O' fun _ => True) (Icc u₁ u₂) w U z ⊆
      Finset.univ.filter (fun j => j ∉ O₀ ∧ Z j ∈ gS φ t₀ ⟨z, u₁, u₂ - u₁, w, U⟩ 16) := by
  intro j hj
  obtain ⟨hjL, u, hu, h1, h2⟩ := Finset.mem_filter.1 hj
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun hj0 => ((live_true_mem O' j).1 hjL) (hO hj0), ?_⟩
  refine ⟨u, ?_, h1, h2⟩
  rw [add_sub_cancel]
  exact hu

/-- The ball count, with a member `i` as centre: the members hit the test of `Z i`. -/
lemma gt_ball_sub {N : ℕ} (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (Z : Config N) (O₀ O' : Finset (Fin N))
    (hO : O₀ ⊆ O') (hsp : ∀ i ∉ O', ‖(Z i).2‖ ≤ (logScale N) ^ 2 ∧ ‖Z i‖ ≤ N)
    (hN : 1 ≤ N) (u : ℝ) (hu : 0 ≤ u) (hlip : ∀ z z' : Phase, ‖ref φ t₀ u z - ref φ t₀ u z'‖ ≤ 2 * ‖z - z'‖)
    (x : Pos) (r : ℝ) (hr : 0 ≤ r) (i : Fin N) (hi : i ∈ ballCount φ t₀ Z (live O' fun _ => True) u r x) :
    ballCount φ t₀ Z (live O' fun _ => True) u r x ⊆
      Finset.univ.filter (fun j => j ∉ O₀ ∧ Z j ∈ gS φ t₀ ⟨Z i, u, 0, 2 * r, (N : ℝ) ^ 2⟩ 16) := by
  have hi' : ‖(ref φ t₀ u (Z i)).1 - x‖ ≤ r := (Finset.mem_filter.1 hi).2
  have hiO : i ∉ O' := (live_true_mem O' i).1 (Finset.mem_filter.1 hi).1
  intro j hj
  obtain ⟨hjL, hjr⟩ := Finset.mem_filter.1 hj
  have hjO' : j ∉ O' := (live_true_mem O' j).1 hjL
  have hjO : j ∉ O₀ := fun h => hjO' (hO h)
  have hjx : ‖(ref φ t₀ u (Z j)).1 - x‖ ≤ r := hjr
  have hiN := hsp i hiO
  have hjN := hsp j hjO'
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, hjO, ?_⟩
  refine ⟨u, ?_, ?_, ?_⟩
  · simp
  · have htri := norm_sub_le_norm_sub_add_norm_sub (ref φ t₀ u (Z i)).1 x (ref φ t₀ u (Z j)).1
    have e : ‖(ref φ t₀ u (Z j)).1 - x‖ = ‖x - (ref φ t₀ u (Z j)).1‖ := norm_sub_rev _ _
    show ‖(ref φ t₀ u (Z i)).1 - (ref φ t₀ u (Z j)).1‖ ≤ 2 * r
    linarith
  · have hL := hlip (Z i) (Z j)
    have hz : ‖Z i - Z j‖ ≤ 2 * (N : ℝ) := by
      have := norm_sub_le (Z i) (Z j)
      linarith [hiN.2, hjN.2]
    have h1 : ‖(ref φ t₀ u (Z i)).2 - (ref φ t₀ u (Z j)).2‖ ≤ 2 * ‖Z i - Z j‖ := gg_snd_close hL
    have hN0 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    show ‖(ref φ t₀ u (Z i)).2 - (ref φ t₀ u (Z j)).2‖ ≤ 16 * (N : ℝ) ^ 2
    have h2 : ‖(ref φ t₀ u (Z i)).2 - (ref φ t₀ u (Z j)).2‖ ≤ 4 * (N : ℝ) := by linarith
    have h3 : (N : ℝ) ≤ (N : ℝ) ^ 2 := by
      nlinarith [hN0]
    nlinarith

/-- The box conditions of a test of the grid of `gt_grid_valid` (with `m = 8`). -/
def GtBox (N : ℕ) (g : GTest) : Prop :=
  ‖g.z.1‖ ≤ (N : ℝ) ^ 8 ∧ ‖g.z.2‖ ≤ (N : ℝ) ^ 8 ∧ GtOk N g ∧ 1 / (N : ℝ) ^ 8 ≤ g.B ∧ g.U ≤ (N : ℝ) ^ 8

lemma gt_eset {e : ℝ} (he : e ∈ ({eWr, eW, eUm, eU} : Set ℝ)) : eWr ≤ e := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at he
  rcases he with h | h | h | h <;> subst h <;> norm_num [eWr, eW, eUm, eU, eP, lStar, eta]

/-- The velocity scale `U = 2^l N^e` is at least `N^{eWr}`. -/
lemma gt_U_ge {e : ℝ} (N : ℕ) (hN : 1 ≤ N) (he : e ∈ ({eWr, eW, eUm, eU} : Set ℝ)) (l : ℕ) :
    sc eWr N ≤ 2 ^ l * sc e N := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : sc eWr N ≤ sc e N := by
    unfold sc
    exact Real.rpow_le_rpow_of_exponent_le hN1 (gt_eset he)
  have h2 : (1 : ℝ) ≤ 2 ^ l := one_le_pow₀ (by norm_num)
  have h3 : 0 ≤ sc e N := by unfold sc; exact Real.rpow_nonneg (Nat.cast_nonneg N) _
  nlinarith

/-- The width bound `10⁴ N^{x} ≤ N^{eWr}` for `x ≤ e_h0`, for large `N`. -/
lemma gt_thr {N : ℕ} (hN : 1 ≤ N) (x : ℝ) (hx : x ≤ eh0) (hT : (10000 : ℝ) ≤ (N : ℝ) ^ (eWr - eh0)) :
    10000 * sc x N ≤ sc eWr N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  unfold sc at *
  have e1 : (N : ℝ) ^ eWr = (N : ℝ) ^ x * (N : ℝ) ^ (eWr - x) := by
    rw [← Real.rpow_add hN0]; ring_nf
  have e2 : (N : ℝ) ^ (eWr - eh0) ≤ (N : ℝ) ^ (eWr - x) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  rw [e1]
  have hx0 : 0 ≤ (N : ℝ) ^ x := Real.rpow_nonneg hN0.le _
  nlinarith

lemma gt_width_mq {N : ℕ} (hN : 1 ≤ N) (x y : ℝ) (hxy : 1 + x + 2 * y ≤ 0) (z : Phase) (u₁ l U : ℝ)
    (hU : 0 < U) (hl : 0 ≤ l) (hlU : l * U ≤ sc x N) :
    (N : ℝ) * gt_mq ⟨z, u₁, l, 10000 * min (sc x N) (sc y N / min (U ^ (3 / 2 : ℝ)) 1), U⟩ ≤ 10 ^ 13 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hsx : 0 < sc x N := by unfold sc; exact Real.rpow_pos_of_pos hN0 _
  have hsy : 0 < sc y N := by unfold sc; exact Real.rpow_pos_of_pos hN0 _
  have hm : 0 < min (U ^ (3 / 2 : ℝ)) 1 := lt_min (Real.rpow_pos_of_pos hU _) zero_lt_one
  set B := 10000 * min (sc x N) (sc y N / min (U ^ (3 / 2 : ℝ)) 1) with hBdef
  have hB0 : 0 < B := by
    rw [hBdef]; exact mul_pos (by norm_num) (lt_min hsx (div_pos hsy hm))
  have hBH : B ≤ 10000 * sc x N := by
    rw [hBdef]; exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
  have hBm : B * min (U ^ (3 / 2 : ℝ)) 1 ≤ 10000 * sc y N := by
    rw [hBdef]
    have := gt_width_mul (U := U) (b := sc y N) hU (sc x N)
    nlinarith [this]
  have hBU : B ≠ 0 := hB0.ne'
  have hmq : gt_mq ⟨z, u₁, l, B, U⟩ = B ^ 2 * (l * U + B) * (min 1 U) ^ 3 :=
    gt_mq_eq ⟨z, u₁, l, B, U⟩ hBU
  have hw := gt_mq_width (l := l) (U := U) (B := B) (H1 := sc x N) (H2 := 10000 * sc x N)
    (bb := 10000 * sc y N) hU hl hB0.le hlU hBH hsx.le (by positivity) hBm
  have hN' := gt_N_fam N hN x y hxy
  rw [hmq]
  calc (N : ℝ) * (B ^ 2 * (l * U + B) * (min 1 U) ^ 3)
      ≤ (N : ℝ) * ((sc x N + 10000 * sc x N) * (10000 * sc y N) ^ 2) :=
        mul_le_mul_of_nonneg_left hw hN0.le
    _ ≤ 10 ^ 13 := hN'

lemma gt_short_mq {N : ℕ} (hN : 1 ≤ N) (z : Phase) (u₁ l U : ℝ) (hU : 0 < U) (hl : 0 ≤ l)
    (hlU : l * U ≤ sc ehs N) (hs : 1 + 3 * ehs + 2 * eds ≤ 0) (hd : eds ≤ 0) :
    (N : ℝ) * gt_mq ⟨z, u₁, l, 10000 * (sc (ehs + eds) N / min 1 U), U⟩ ≤ 10 ^ 13 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hsx : 0 < sc (ehs + eds) N := by unfold sc; exact Real.rpow_pos_of_pos hN0 _
  have hm : 0 < min 1 U := lt_min zero_lt_one hU
  have hB0 : 0 < 10000 * (sc (ehs + eds) N / min 1 U) := by positivity
  rw [gt_mq_eq _ hB0.ne']
  have hM := gt_M_short (U := U) (l := l) N hU hl hlU
  have hK := gt_N_short N hN hs hd
  have hN0' : (0 : ℝ) ≤ N := hN0.le
  calc (N : ℝ) * ((10000 * (sc (ehs + eds) N / min 1 U)) ^ 2 * (l * U + 10000 * (sc (ehs + eds) N / min 1 U))
        * (min 1 U) ^ 3)
      ≤ (N : ℝ) * (10 ^ 8 * (sc (ehs + eds) N) ^ 2 * sc ehs N + 10 ^ 12 * (sc (ehs + eds) N) ^ 3) :=
        mul_le_mul_of_nonneg_left hM hN0'
    _ ≤ 10 ^ 8 + 10 ^ 12 := hK
    _ ≤ 10 ^ 13 := by norm_num

lemma gt_scD_cube (N : ℕ) (hN : 1 ≤ N) : scD N ^ 3 = 1 / (N : ℝ) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  unfold scD
  rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
  norm_num
  exact Real.rpow_neg_one _ |>.trans (by simp)

/-- The ball test of a label: `N · B³ = 8000 L³` for `B = 20 L scD`. -/
lemma gt_ball_mq {N : ℕ} (hN : 2 ≤ N) (z : Phase) (u : ℝ) :
    (N : ℝ) * gt_mq ⟨z, u, 0, 2 * (10 * logScale N * scD N), (N : ℝ) ^ 2⟩ ≤ 8000 * logScale N ^ 3 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hmin : min (1 : ℝ) ((N : ℝ) ^ 2) = 1 := min_eq_left (one_le_pow₀ hN1)
  have hc := gt_scD_cube N (by omega)
  have hN0 : (0 : ℝ) < N := by linarith
  have key : gt_mq ⟨z, u, 0, 2 * (10 * logScale N * scD N), (N : ℝ) ^ 2⟩
      = (2 * (10 * logScale N * scD N)) ^ 3 := by
    unfold gt_mq
    simp only [zero_mul, zero_div, zero_add, one_mul, hmin, one_pow, mul_one]
  rw [key]
  have e : (N : ℝ) * (2 * (10 * logScale N * scD N)) ^ 3 = 8000 * logScale N ^ 3 * ((N : ℝ) * scD N ^ 3) := by
    ring
  rw [e, hc]
  have : (N : ℝ) * (1 / (N : ℝ)) = 1 := by field_simp
  rw [this, mul_one]

end ChaosF.Proofs
