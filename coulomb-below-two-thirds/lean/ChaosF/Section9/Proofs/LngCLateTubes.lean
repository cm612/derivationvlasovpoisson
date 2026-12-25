module

public import ChaosF.Section9.Proofs.LngCWrap
public import ChaosF.Section9.Proofs.LngCSlowUnif

/-! # Dyadic speed tubes at the dagger scale -/

@[expose] public section
namespace ChaosF.Proofs
open S3 (Block Entries sc)
open S9 Set Classical

private lemma lngC_late_grid_lower {N : ℕ} (hN : 2 ≤ N) (l : ℕ) :
    sc xr N / 4 ≤ (2 : ℝ)^l * (sc xr N / 4) :=
  le_mul_of_one_le_left (div_nonneg (lp_sc_pos (by exact_mod_cast hN) xr).le (by norm_num))
    (one_le_pow₀ (by norm_num))

def lngC_LateGrid {N : ℕ} (D : Block N) (H : Entries N) (t : ℝ) (Q : Pm) (m : ℕ) : Prop :=
  ∀ z ∈ Icc (1 / 1000 : ℝ) (261 / 1000 + xD), ∀ l : ℕ, let U := 2 ^ l * (sc xr N / 4)
    U ≤ (N : ℝ) ^ (5 : ℝ) → lngC_Tubes Q m D H t z U

theorem lngC_late_tubes (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (r : RunConst) (hr : r.Pos) :
  ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ P : Pm, P.Big m₁ κ₀ ∅ → ∀ Cs : ℝ, 0 < Cs →
    ∃ N₀ : ℕ, ∀ E : Env, E.ζ = ζ → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ (R : Run N) (Z : ℝ → Config N) (te : ℝ) (g : ℕ) (D : Block N),
      Over pad Cf cf r E R Z te g D → Ready P D T pad Cf cf E.f →
      ∀ H : Entries N, IsHistory D H → ∀ n t, Prefix D H Cs n t →
        ∃ Q : Pm, Q.Lv N = sc (P.κ/1000) N ∧ lngC_LateGrid D H t Q m₁ := by
  obtain ⟨m₁, κ₀, hκ₀, h⟩ := lngC_tubes_unif lngC_slow_unif ζ hζ T pad Cf cf r hr (1/1000) (by norm_num)
  refine ⟨max m₁ 7, κ₀, hκ₀, ?_⟩
  intro P hP Cs hCs
  have hP' : P.Big m₁ κ₀ ∅ := ⟨(le_max_left _ _).trans hP.m, hP.κ, hP.𝒵, hP.pos⟩
  obtain ⟨C, _, m, N₁, h₁⟩ := h P hP' Cs hCs
  obtain ⟨N₂, h₂⟩ := pth_log_small C (P.κ/1000) m (by positivity [hP.κ.1])
  refine ⟨max N₁ N₂, ?_⟩
  intro E hEζ hET N hN₀ hN R Z te g D hOver hReady H hH n t hprefix
  let Q : Pm := {P with κ := P.κ/50}
  have hQ : Q.Lv N = sc (P.κ/1000) N := by
    change sc (P.κ / 50 / 20) N = _
    congr 1
    ring
  have hlog : C * logScale N ^ m ≤ Q.Lv N := by
    rw [hQ]
    exact (div_le_one₀ (lp_sc_pos (by exact_mod_cast hN) (P.κ/1000))).mp
      ((h₂ N ((le_max_right _ _).trans hN₀)).trans (by norm_num))
  refine ⟨Q, hQ, ?_⟩
  intro z hz l U hU
  have hU' : U ≤ (N : ℝ)^5 := by
    simpa only [show (5 : ℝ) = (5 : ℕ) by norm_num, Real.rpow_natCast] using hU
  exact h₁ E hEζ hET N ((le_max_left _ _).trans hN₀) hN R Z te g D hOver hReady H hH n t hprefix
    Q hlog (max m₁ 7) (le_max_right _ _) z hz U (lngC_late_grid_lower hN l) hU'

end ChaosF.Proofs
