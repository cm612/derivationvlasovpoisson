module

public import ChaosF.Section4.Proofs.PrcProbB

/-! # Part F, Section 4: pair probability (P1, `S:prices`)

For a mark `z` and `z'`, the set of marks `z'` with `pr ≤ r` and `pu ≤ u` is covered by the
product balls at the mesh times `s_k = a + k r/(3u)`, `k ≤ 3uh/r`, each of mass at most
`C r³ u³`; there are at most `4uh/r` of them, which gives `C h r² u⁴`. -/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory
open scoped ENNReal

open ChaosF

/-- The product ball of radius `2r` in position and `3u` in velocity, around the mark `z` at the
mesh time `s`, in the coordinates of `prc_ball_pair_mass`. -/
def prc_mesh_ball {N : ℕ} (I : Step N) (E : Env) (back : Bool) (z : Phase) (r u s : ℝ) :
    Set Phase :=
  {w | ‖(I.path E back s z).1 - (I.path E back s w).1‖ ≤ 2 * r ∧
    ‖(I.path E back s z).2 - (I.path E back s w).2‖ ≤ 3 * u}

lemma prc_mesh_ball_mass {N : ℕ} (I : Step N) (E : Env) {pad Cf cf : ℝ} (hE : E.Good pad Cf cf)
    (ht : I.InTime E.T) (back : Bool) (z : Phase) {r u s v : ℝ} (hr : 0 ≤ r) (hu : 0 ≤ u)
    (hs : s ∈ Icc I.a I.b) (hvol : volume (Metric.closedBall (0 : Pos) 1) = ENNReal.ofReal v)
    (hv0 : 0 ≤ v) :
    RepulsiveChaos.markLaw E.f (I.from' back) (prc_mesh_ball I E back z r u s) ≤
      ENNReal.ofReal (Cf * ((2 * r) ^ 3 * v) * ((3 * u) ^ 3 * v)) := by
  have hCf : 0 ≤ Cf := hE.data.C_pos.le
  have ha : 0 ≤ (2 * r) ^ 3 := pow_nonneg (by linarith) 3
  have hb : 0 ≤ (3 * u) ^ 3 := pow_nonneg (by linarith) 3
  have hm := prc_ball_pair_mass hE.data hE.flow (miss_padded hE ht hs)
    (miss_padded hE ht (miss_from_mem ht back)) (I.path E back s z).1 (I.path E back s z).2
    (ρ₁ := 2 * r) (ρ₂ := 3 * u) (by linarith) (by linarith)
  refine hm.trans (le_of_eq ?_)
  rw [hvol, ENNReal.ofReal_mul (mul_nonneg hCf (mul_nonneg ha hv0)), ENNReal.ofReal_mul hCf,
    ENNReal.ofReal_mul ha, ENNReal.ofReal_mul hb]

/-- **Pair probability** (P1).  For a mark `z` of speed at most `L²`, and `ε ≤ r ≤ 1`, `r/h ≤ u ≤ 4L²`,
the law at the start of the step gives the pair the bound `C L^m h r² u⁴`. -/
theorem prc_pair_prob_proof (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ I : Step N, I.Scales → I.InTime T → ∀ (back : Bool) (z : Phase), ‖z.2‖ ≤ logScale N ^ 2 →
      ∀ r u : ℝ, E.ε N ≤ r → r ≤ 1 → r / I.h ≤ u → u ≤ 4 * logScale N ^ 2 →
        RepulsiveChaos.markLaw E.f (I.from' back)
          {z' | ‖z'.2‖ ≤ logScale N ^ 2 ∧ I.pr E back z z' ≤ r ∧ I.pu E back z z' ≤ u}
          ≤ ENNReal.ofReal (C * logScale N ^ m * (I.h * r ^ 2 * u ^ 4)) := by
  classical
  obtain ⟨N₀, hN₀⟩ := ratio_small_steps (|Cf| + 1) (by positivity)
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = (volume (Metric.closedBall (0 : Pos) 1)).toReal := ⟨_, rfl⟩
  have hvol : volume (Metric.closedBall (0 : Pos) 1) = ENNReal.ofReal v := by
    rw [hv, ENNReal.ofReal_toReal measure_closedBall_lt_top.ne]
  have hv0 : 0 ≤ v := by rw [hv]; exact ENNReal.toReal_nonneg
  refine ⟨864 * (|Cf| + 1) * (v ^ 2 + 1), by positivity, 0, N₀, ?_⟩
  intro E hE hET N hNN hN2 I hI ht back z _hz r u hεr _hr1 hru _hu4
  subst hET
  have hCf0 : 0 < Cf := hE.data.C_pos
  obtain ⟨hh0, hh1, -, -, -⟩ := miss_step_scales I hN2 hI
  obtain ⟨hs1, hs2⟩ := hN₀ N hNN hN2 I hI
  have hC1 : Cf ≤ |Cf| + 1 := by linarith [le_abs_self Cf]
  have hsmall : Cf * I.h ≤ 1 / 16 := (mul_le_mul_of_nonneg_right hC1 hh0.le).trans hs1
  have hsmall2 : Cf * I.h ^ 2 ≤ 1 / 16 := (mul_le_mul_of_nonneg_right hC1 (sq_nonneg _)).trans hs2
  have he : 0 < E.ε N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hr : 0 < r := lt_of_lt_of_le he hεr
  have hu : 0 < u := lt_of_lt_of_le (div_pos hr hh0) hru
  have hrh : r ≤ I.h * u := by
    have := (div_le_iff₀ hh0).1 hru
    linarith [mul_comm u I.h]
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = r / (3 * u) := ⟨_, rfl⟩
  have hδ : 0 < δ := by rw [hδdef]; exact div_pos hr (by linarith)
  set S : Finset ℕ := (Finset.range (⌊3 * (u * I.h / r)⌋₊ + 1)).filter
    (fun k : ℕ => I.a + k * δ ∈ Icc I.a I.b) with hS
  have hsub : {z' : Phase | ‖z'.2‖ ≤ logScale N ^ 2 ∧ I.pr E back z z' ≤ r ∧ I.pu E back z z' ≤ u} ⊆
      ⋃ k ∈ S, prc_mesh_ball I E back z r u (I.a + k * δ) := by
    intro w hw
    obtain ⟨-, hpr, hpu⟩ := hw
    obtain ⟨k, hk, hmem, h1, h2⟩ := prc_mesh_point I E hE ht hN2 back z w r u δ hsmall hsmall2
      hh0 hh1 hεr hru hpr hpu hδdef
    exact Set.mem_iUnion₂.2 ⟨k, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hk), hmem⟩,
      ⟨h1, h2⟩⟩
  have hY : 0 ≤ Cf * ((2 * r) ^ 3 * v) * ((3 * u) ^ 3 * v) :=
    mul_nonneg (mul_nonneg hCf0.le (mul_nonneg (pow_nonneg (by linarith) 3) hv0))
      (mul_nonneg (pow_nonneg (by linarith) 3) hv0)
  have hmass : ∀ k ∈ S, RepulsiveChaos.markLaw E.f (I.from' back)
      (prc_mesh_ball I E back z r u (I.a + k * δ)) ≤
        ENNReal.ofReal (Cf * ((2 * r) ^ 3 * v) * ((3 * u) ^ 3 * v)) := by
    intro k hk
    exact prc_mesh_ball_mass I E hE ht back z hr.le hu.le (Finset.mem_filter.1 hk).2 hvol hv0
  have hcardN : S.card ≤ ⌊3 * (u * I.h / r)⌋₊ + 1 :=
    (Finset.card_filter_le _ _).trans (by simp)
  have hK : ((⌊3 * (u * I.h / r)⌋₊ : ℕ) : ℝ) ≤ 3 * (u * I.h / r) :=
    Nat.floor_le (by have := div_nonneg (mul_nonneg hu.le hh0.le) hr.le; linarith)
  have hq1 : 1 ≤ u * I.h / r := by
    rw [le_div_iff₀ hr]
    linarith [mul_comm u I.h]
  have hcard : (S.card : ℝ) ≤ 4 * (u * I.h / r) := by
    have : (S.card : ℝ) ≤ ((⌊3 * (u * I.h / r)⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast hcardN
    push_cast at this
    linarith
  have hid : 4 * (u * I.h / r) * (Cf * ((2 * r) ^ 3 * v) * ((3 * u) ^ 3 * v)) =
      864 * Cf * v ^ 2 * (I.h * r ^ 2 * u ^ 4) := by
    field_simp
    ring
  have hCC : Cf * v ^ 2 ≤ (|Cf| + 1) * (v ^ 2 + 1) := by
    nlinarith [mul_le_mul_of_nonneg_right hC1 (sq_nonneg v), abs_nonneg Cf]
  have hP : 0 ≤ I.h * r ^ 2 * u ^ 4 :=
    mul_nonneg (mul_nonneg hh0.le (sq_nonneg r)) (by positivity)
  have hreal : (S.card : ℝ) * (Cf * ((2 * r) ^ 3 * v) * ((3 * u) ^ 3 * v)) ≤
      864 * (|Cf| + 1) * (v ^ 2 + 1) * (I.h * r ^ 2 * u ^ 4) := by
    calc (S.card : ℝ) * (Cf * ((2 * r) ^ 3 * v) * ((3 * u) ^ 3 * v))
        ≤ 4 * (u * I.h / r) * (Cf * ((2 * r) ^ 3 * v) * ((3 * u) ^ 3 * v)) :=
          mul_le_mul_of_nonneg_right hcard hY
      _ = 864 * Cf * v ^ 2 * (I.h * r ^ 2 * u ^ 4) := hid
      _ ≤ 864 * (|Cf| + 1) * (v ^ 2 + 1) * (I.h * r ^ 2 * u ^ 4) := by
          apply mul_le_mul_of_nonneg_right _ hP
          nlinarith [hCC]
  calc RepulsiveChaos.markLaw E.f (I.from' back)
        {z' | ‖z'.2‖ ≤ logScale N ^ 2 ∧ I.pr E back z z' ≤ r ∧ I.pu E back z z' ≤ u}
      ≤ RepulsiveChaos.markLaw E.f (I.from' back)
          (⋃ k ∈ S, prc_mesh_ball I E back z r u (I.a + k * δ)) := measure_mono hsub
    _ ≤ ∑ k ∈ S, RepulsiveChaos.markLaw E.f (I.from' back)
          (prc_mesh_ball I E back z r u (I.a + k * δ)) :=
          measure_biUnion_finset_le S (fun k : ℕ => prc_mesh_ball I E back z r u (I.a + k * δ))
    _ ≤ ∑ _k ∈ S, ENNReal.ofReal (Cf * ((2 * r) ^ 3 * v) * ((3 * u) ^ 3 * v)) :=
          Finset.sum_le_sum hmass
    _ = ENNReal.ofReal (∑ _k ∈ S, Cf * ((2 * r) ^ 3 * v) * ((3 * u) ^ 3 * v)) :=
          (ENNReal.ofReal_sum_of_nonneg (fun _ _ => hY)).symm
    _ = ENNReal.ofReal ((S.card : ℝ) * (Cf * ((2 * r) ^ 3 * v) * ((3 * u) ^ 3 * v))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ENNReal.ofReal (864 * (|Cf| + 1) * (v ^ 2 + 1) * (I.h * r ^ 2 * u ^ 4)) :=
          ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal (864 * (|Cf| + 1) * (v ^ 2 + 1) * logScale N ^ 0 * (I.h * r ^ 2 * u ^ 4)) := by
          rw [pow_zero, mul_one]

end ChaosF.Proofs
