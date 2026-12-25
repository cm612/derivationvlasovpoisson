module

public import ChaosF.Section9.Proofs.LngCCapFastUnif

/-! Combine the uniform weighted tube estimates in the two speed ranges. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc eW)
open S9 Set

def lngC_SlowUnif : Prop :=
  ∀ (ζ : ℝ → ℝ), Cutoff ζ → ∀ (T pad Cf cf : ℝ) (r : RunConst), r.Pos →
    ∀ z₀ : ℝ, 0 < z₀ →
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ P : Pm, P.Big m₁ κ₀ ∅ → ∀ Cs : ℝ, 0 < Cs →
      ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.ζ = ζ → E.T = T → ∀ N ≥ N₀, 2 ≤ N →
      ∀ (R : Run N) (Z : ℝ → Config N) (te : ℝ) (g : ℕ) (D : Block N),
        Over pad Cf cf r E R Z te g D → Ready P D T pad Cf cf E.f →
        ∀ H : Entries N, IsHistory D H → ∀ n t, Prefix D H Cs n t →
        ∀ Q : Pm, C * logScale N ^ m ≤ Q.Lv N → ∀ M ≥ 7,
        ∀ z ∈ Icc z₀ (261/1000 + xD), ∀ U : ℝ, sc xr N / 4 ≤ U →
          U < logScale N ^ 4 * sc eW N → U ≤ (N:ℝ)^5 → lngC_Tubes Q M D H t z U

theorem lngC_tubes_unif (hs : lngC_SlowUnif)
    (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (r : RunConst) (hr : r.Pos)
    (z₀ : ℝ) (hz₀ : 0 < z₀) :
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ P : Pm, P.Big m₁ κ₀ ∅ → ∀ Cs : ℝ, 0 < Cs →
      ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.ζ = ζ → E.T = T → ∀ N ≥ N₀, 2 ≤ N →
      ∀ (R : Run N) (Z : ℝ → Config N) (te : ℝ) (g : ℕ) (D : Block N),
        Over pad Cf cf r E R Z te g D → Ready P D T pad Cf cf E.f →
        ∀ H : Entries N, IsHistory D H → ∀ n t, Prefix D H Cs n t →
        ∀ Q : Pm, C * logScale N ^ m ≤ Q.Lv N → ∀ M ≥ 7,
        ∀ z ∈ Icc z₀ (261/1000 + xD), ∀ U : ℝ, sc xr N / 4 ≤ U →
          U ≤ (N:ℝ)^5 → lngC_Tubes Q M D H t z U := by
  obtain ⟨ms, κs, hκs, hslow⟩ := hs ζ hζ T pad Cf cf r hr z₀ hz₀
  obtain ⟨mf, κf, hκf, hfast⟩ := lngC_cap_fast_unif ζ hζ T pad Cf cf r hr z₀ hz₀
  refine ⟨max ms mf, min κs κf, lt_min hκs hκf, ?_⟩
  intro P hP Cs hCs
  have hbig {m : ℕ} {κ : ℝ} (hm : m ≤ max ms mf) (hκ : min κs κf ≤ κ) : P.Big m κ ∅ :=
    ⟨hm.trans hP.m, ⟨hP.κ.1, hP.κ.2.trans hκ⟩, hP.𝒵, hP.pos⟩
  obtain ⟨Cs', hCs', ps, Ns, hS⟩ := hslow P (hbig (le_max_left _ _) (min_le_left _ _)) Cs hCs
  obtain ⟨Cf', hCf', pf, Nf, hF⟩ := hfast P (hbig (le_max_right _ _) (min_le_right _ _)) Cs hCs
  refine ⟨Cs' + Cf', by positivity, max ps pf, max Ns Nf, ?_⟩
  intro E hEζ hET N hN₀ hN R Z te g D hOver hReady H hH n t hprefix Q hQ M hM z hz U hlo hhi
  have hlog := st_logScale_one hN
  have hLg {C : ℝ} {p : ℕ} (hC : C ≤ Cs' + Cf') (hp : p ≤ max ps pf) :
      C * logScale N ^ p ≤ Q.Lv N :=
    (mul_le_mul hC (pow_le_pow_right₀ hlog hp) (by positivity) (by positivity)).trans hQ
  rcases lt_or_ge U (logScale N ^ 4 * sc eW N) with h | h
  · exact hS E hEζ hET N ((le_max_left _ _).trans hN₀) hN R Z te g D hOver hReady H hH n t hprefix
      Q (hLg (le_add_of_nonneg_right hCf'.le) (le_max_left _ _)) M hM z hz U hlo h hhi
  · exact hF E hEζ hET N ((le_max_right _ _).trans hN₀) hN R Z te g D hOver hReady H hH n t hprefix
      Q (hLg (le_add_of_nonneg_left hCs'.le) (le_max_right _ _)) M hM z hz U hlo h hhi

end ChaosF.Proofs
