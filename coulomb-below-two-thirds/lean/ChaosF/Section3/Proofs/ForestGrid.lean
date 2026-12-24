module

public import ChaosF.Section3.Proofs.VisitCountsGrid
public import ChaosF.Section3.Proofs.ForestRate
public import ChaosF.Section3.Proofs.ForestAdd

/-! # The grid of forest tests (`fo_`)

The lines of a forest tube are rounded: the base point and the velocity of the line to the mesh
`ε = N^{-(m+3)}`, and the start time to the same mesh; the length, the width and the speed are fixed
numbers.  The grid has `N^{O(m)}` tests per speed. -/

@[expose] public section

open MeasureTheory Set Finset Classical
open scoped ENNReal

namespace ChaosF.Proofs

open ChaosF S3 VisitTest

/-- The mesh of the forest grid. -/
noncomputable def fo_eps (N m : ℕ) : ℝ := 1 / (N : ℝ) ^ (m + 3)

/-- The number of mesh points per coordinate. -/
noncomputable def fo_n (N m : ℕ) : ℕ := ⌈(N : ℝ) ^ m / fo_eps N m⌉₊ + 1

/-- The grid of velocities and base points. -/
noncomputable def fo_Vg (N m : ℕ) : Finset Pos := vc_vgrid (fo_eps N m) (fo_n N m)

/-- The fixed length of a grid test, `2 θ₂ / max(1, U₂)`. -/
noncomputable def fo_len (N : ℕ) (g U₂ : ℝ) : ℝ := 2 * (theta2 N g / max 1 U₂)

/-- The grid of start times. -/
noncomputable def fo_S (N m : ℕ) (g U₂ : ℝ) : Finset ℝ :=
  ((Finset.range (fo_n N m + 1)).image (fun j : ℕ => fo_eps N m * j)).filter
    (fun s => s ≤ 3 * sc eH N - fo_len N g U₂) ∪ {3 * sc eH N - fo_len N g U₂}

/-- The grid test of a line through `z` starting at `s`. -/
noncomputable def fo_test (N : ℕ) (K g U₂ : ℝ) (z : Phase) (s : ℝ) : VisitTest :=
  ⟨fun u => (z.1 + u • z.2, z.2), s, fo_len N g U₂, (K + 1) * (theta2 N g * sc eW N / J2 N g), U₂⟩

/-- The grid of tests with speed `U₂`. -/
noncomputable def fo_Gam (N m : ℕ) (g K U₂ : ℝ) : Finset VisitTest :=
  ((fo_Vg N m ×ˢ fo_Vg N m) ×ˢ fo_S N m g U₂).image (fun x => fo_test N K g U₂ x.1 x.2)

lemma fo_key (a N : ℕ) (hN : 2 ≤ N) : 2 * N ^ a + 3 ≤ (2 * N) ^ (a + 2) := by
  have h1 : 1 ≤ N ^ a := Nat.one_le_pow _ _ (by omega)
  have h2 : N ^ a ≤ (2 * N) ^ a := Nat.pow_le_pow_left (by omega) a
  have h3 : (2 * N) ^ (a + 2) = (2 * N) ^ a * (2 * N) ^ 2 := pow_add _ _ _
  have h4 : 16 ≤ (2 * N) ^ 2 := by nlinarith
  rw [h3]
  nlinarith [Nat.mul_le_mul_left ((2 * N) ^ a) h4]

lemma fo_n_eq (N m : ℕ) (hN : 2 ≤ N) : fo_n N m = N ^ (2 * m + 3) + 1 := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hq : (N : ℝ) ^ m / fo_eps N m = ((N ^ (2 * m + 3) : ℕ) : ℝ) := by
    unfold fo_eps
    push_cast
    rw [show 2 * m + 3 = m + (m + 3) by ring, pow_add]
    field_simp
    ring
  unfold fo_n
  rw [hq, Nat.ceil_natCast]

lemma fo_card_bound (m N : ℕ) (hN : 2 ≤ N) (g K U₂ : ℝ) :
    (fo_Vg N m).card ≤ (2 * N) ^ (6 * m + 15) ∧ (fo_S N m g U₂).card ≤ (2 * N) ^ (2 * m + 5) ∧
      (fo_Gam N m g K U₂).card ≤ (2 * N) ^ (14 * m + 35) := by
  have hn := fo_n_eq N m hN
  have hkey := fo_key (2 * m + 3) N hN
  have hV : (fo_Vg N m).card ≤ (2 * N) ^ (6 * m + 15) := by
    refine (vc_vgrid_card _ _).trans ?_
    rw [hn]
    calc (2 * (N ^ (2 * m + 3) + 1) + 1) ^ 3 ≤ ((2 * N) ^ (2 * m + 3 + 2)) ^ 3 :=
          Nat.pow_le_pow_left (by omega) 3
      _ = (2 * N) ^ (6 * m + 15) := by rw [← pow_mul]; ring_nf
  have hS : (fo_S N m g U₂).card ≤ (2 * N) ^ (2 * m + 5) := by
    unfold fo_S
    refine (Finset.card_union_le _ _).trans ?_
    have h1 := Finset.card_filter_le ((Finset.range (fo_n N m + 1)).image (fun j : ℕ => fo_eps N m * j))
      (fun s => s ≤ 3 * sc eH N - fo_len N g U₂)
    have h2 := Finset.card_image_le (s := Finset.range (fo_n N m + 1)) (f := fun j : ℕ => fo_eps N m * j)
    rw [Finset.card_range] at h2
    have h3 : ({3 * sc eH N - fo_len N g U₂} : Finset ℝ).card = 1 := Finset.card_singleton _
    have hkey : 2 * N ^ (2 * m + 3) + 3 ≤ (2 * N) ^ (2 * m + 5) := fo_key (2 * m + 3) N hN
    rw [h3]
    omega
  refine ⟨hV, hS, ?_⟩
  unfold fo_Gam
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, Finset.card_product]
  have hpow : (2 * N) ^ (6 * m + 15) * (2 * N) ^ (6 * m + 15) * (2 * N) ^ (2 * m + 5) = (2 * N) ^ (14 * m + 35) := by
    rw [← pow_add, ← pow_add]; ring_nf
  rw [← hpow]
  exact Nat.mul_le_mul (Nat.mul_le_mul hV hV) hS

/-- Cardinality of the grids: `N^{O(m)}`. -/
theorem fo_card (m : ℕ) : ∀ N : ℕ, 2 ≤ N → ∀ g K U₂ : ℝ,
    (fo_Gam N m g K U₂).card ≤ (2 * N) ^ (14 * m + 35) ∧ (fo_Vg N m).card ≤ (2 * N) ^ (14 * m + 35) := by
  intro N hN g K U₂
  obtain ⟨hV, -, hG⟩ := fo_card_bound m N hN g K U₂
  exact ⟨hG, hV.trans (Nat.pow_le_pow_right (by omega) (by omega))⟩

lemma fo_eps_eq (N m : ℕ) (hN : 1 ≤ N) : fo_eps N m = (N : ℝ) ^ (-((m : ℝ) + 3)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  unfold fo_eps
  rw [Real.rpow_neg hN0.le, show (m : ℝ) + 3 = ((m + 3 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  simp [one_div]

lemma fo_v1_le (g : ℝ) (hg : g ∈ Icc cStar EStar) : v1 g ≤ 4 := by
  obtain ⟨hg1, hg2⟩ := hg
  unfold v1 affineLevel cStar EStar at *
  norm_num
  linarith

lemma fo_v1_nonneg (g : ℝ) (hg : g ∈ Icc cStar EStar) : 0 ≤ v1 g := by
  obtain ⟨hg1, hg2⟩ := hg
  unfold v1 affineLevel cStar EStar at *
  norm_num
  linarith

lemma fo_eP_le : eP ≤ 1 / 2 := by unfold eP eta; norm_num

lemma fo_eP_nonneg : 0 ≤ eP := by unfold eP eta; norm_num

lemma fo_v2_nonneg (g : ℝ) (hg : g ∈ Icc cStar EStar) : 0 ≤ v2 g := by
  obtain ⟨hg1, hg2⟩ := hg
  unfold v2 affineLevel cStar EStar at *
  norm_num
  linarith

/-- Velocities: every velocity of norm at most `N^m` is approximated by the grid with error `ε`. -/
theorem fo_vel (m : ℕ) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ v : Pos, ‖v‖ ≤ (N : ℝ) ^ m → ∃ w ∈ fo_Vg N m,
    ∀ g ∈ Icc cStar EStar, ‖v - w‖ ≤ sc (-(v1 g) * eP) N := by
  refine ⟨1, fun N hN v hv => ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hε : 0 < fo_eps N m := by unfold fo_eps; positivity
  obtain ⟨w, hw, hdist⟩ := vc_vgrid_approx (ε := fo_eps N m) (R := (N : ℝ) ^ m) hε hv
  refine ⟨w, hw, fun g hg => hdist.trans ?_⟩
  rw [fo_eps_eq N m hN]
  unfold sc
  apply Real.rpow_le_rpow_of_exponent_le hN1
  have h4 := fo_v1_le g hg
  have h0 := fo_v1_nonneg g hg
  have he := fo_eP_le
  have hp := fo_eP_nonneg
  have : v1 g * eP ≤ 4 * eP := mul_le_mul_of_nonneg_right h4 hp
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  linarith

lemma fo_S2 (N : ℕ) (hN : 0 < (N : ℝ)) (β : ℝ) : scS β N ^ 2 = sc (β - 1) N := by
  unfold scS sc
  rw [Real.sq_sqrt (by unfold charge coreRadius; positivity)]
  unfold charge coreRadius
  rw [Real.rpow_sub hN, Real.rpow_neg hN.le, Real.rpow_one]
  field_simp

lemma fo_ratio (N : ℕ) (hN : 0 < (N : ℝ)) (a b c d : ℝ) :
    sc a N * sc b N / (sc c N * sc d N) = sc (a + b - c - d) N := by
  unfold sc
  rw [show a + b - c - d = (a + b) - (c + d) by ring, Real.rpow_sub hN, Real.rpow_add hN, Real.rpow_add hN]

/-- The forest list size at the level `E_*`, for the speeds `U₂ ≥ sc(-v2 g eP)/2`. -/
theorem fo_size : ∀ β : ℝ, BetaRange β → ∀ N : ℕ, 1 ≤ N → ∀ g ∈ Icc cStar EStar, ∀ U₂ k : ℝ,
    sc (-(v2 g) * eP) N / 2 ≤ U₂ → 0 ≤ k → forestListSize β N k g U₂ 1 ≤ 2 * k * (N : ℝ) ^ (-(1 / 100 : ℝ)) := by
  intro β hβ N hN g hg U₂ k hU hk
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hsv : 0 < sc (-(v2 g) * eP) N := by unfold sc; exact Real.rpow_pos_of_pos hN0 _
  have hsle : sc (-(v2 g) * eP) N ≤ 1 := by
    unfold sc
    apply Real.rpow_le_one_of_one_le_of_nonpos hN1
    have hv2 := fo_v2_nonneg g hg
    have hp := fo_eP_nonneg
    nlinarith
  have hmin : sc (-(v2 g) * eP) N / 2 ≤ min 1 U₂ := le_min (by linarith) hU
  have hD : 0 < sc (eD g) N := by unfold sc; exact Real.rpow_pos_of_pos hN0 _
  have hA : 0 < sc (T2 g * eP) N := by unfold sc; exact Real.rpow_pos_of_pos hN0 _
  have hmpos : 0 < sc (-(v2 g) * eP) N / 2 := by linarith
  unfold forestListSize
  rw [one_mul, fo_S2 N hN0 β]
  have h1 : k * sc (β - 1) N * sc (T2 g * eP) N / (sc (eD g) N * min 1 U₂) ≤
      k * sc (β - 1) N * sc (T2 g * eP) N / (sc (eD g) N * (sc (-(v2 g) * eP) N / 2)) := by
    apply div_le_div_of_nonneg_left _ (mul_pos hD hmpos)
    · exact mul_le_mul_of_nonneg_left hmin hD.le
    · exact mul_nonneg (mul_nonneg hk (by unfold sc; exact Real.rpow_nonneg hN0.le _)) hA.le
  have h2 : k * sc (β - 1) N * sc (T2 g * eP) N / (sc (eD g) N * (sc (-(v2 g) * eP) N / 2)) =
      2 * k * (sc (β - 1) N * sc (T2 g * eP) N / (sc (eD g) N * sc (-(v2 g) * eP) N)) := by
    field_simp
  have h3 : sc (β - 1) N * sc (T2 g * eP) N / (sc (eD g) N * sc (-(v2 g) * eP) N) =
      sc ((β - 1) + T2 g * eP - eD g - (-(v2 g) * eP)) N := fo_ratio N hN0 _ _ _ _
  have hE : (β - 1) + T2 g * eP - eD g - (-(v2 g) * eP) ≤ -(1 / 100 : ℝ) := by
    obtain ⟨hb1, hb2⟩ := hβ
    obtain ⟨hg1, hg2⟩ := hg
    unfold T2 eD v2 affineLevel ed0 eP eta cStar EStar at *
    norm_num
    linarith
  have h4 : sc ((β - 1) + T2 g * eP - eD g - (-(v2 g) * eP)) N ≤ (N : ℝ) ^ (-(1 / 100 : ℝ)) := by
    unfold sc
    exact Real.rpow_le_rpow_of_exponent_le hN1 hE
  refine h1.trans ?_
  rw [h2, h3]
  exact mul_le_mul_of_nonneg_left h4 (by linarith)

end ChaosF.Proofs
