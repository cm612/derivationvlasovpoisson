module

public import ChaosF.Section9.Proofs.LngCLateBlock

/-! # The common catalogue of fast predecessors -/

@[expose] public section
namespace ChaosF.Proofs
open S3 (Block Entries VisitTest sc)
open S9 Set Classical

theorem lngC_late_fast (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (r : RunConst) (hr : r.Pos) :
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ P : Pm, P.Big m₁ κ₀ ∅ → ∀ Cs : ℝ, 0 < Cs →
    ∃ N₀ : ℕ, ∀ E : Env, E.ζ = ζ → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ (R : Run N) (Z : ℝ → Config N) (te : ℝ) (g : ℕ) (D : Block N),
      Over pad Cf cf r E R Z te g D → Ready P D T pad Cf cf E.f →
      ∀ H : Entries N, IsHistory D H → ∀ n t, Prefix D H Cs n t →
      ∃ L : Finset VisitTest, (L.card : ℝ) ≤ sc (-(3 * P.κ)) N * D.k ∧
        (∀ τ ∈ L, LOk P D τ ∧ τ.mean ≤ sc (75 / 1000 - 1) N) ∧
        ∀ i, lngC_LateFast D H t i → ∃ τ ∈ L, ∃ u, Hits P D τ u i := by
  obtain ⟨mt,kt,hkt,ht⟩ := lngC_late_tubes ζ hζ T pad Cf cf r hr
  obtain ⟨ma,ka,hka,ha⟩ := lngB_regular (lngB_strong sv_projected_virial) ζ hζ T pad Cf cf
  refine ⟨7+mt+ma,min (1/1000000000) (min kt ka),lt_min (by norm_num) (lt_min hkt hka),?_⟩
  intro P hp Cs hCs
  obtain ⟨hk0,hkt',hka'⟩ := (show P.κ ≤ 1/1000000000 ∧ P.κ ≤ kt ∧ P.κ ≤ ka by
    simpa only [le_min_iff] using hp.κ.2)
  have hm := hp.m
  obtain ⟨C,hC,Na,hNa⟩ := ha P ⟨by omega,⟨hp.κ.1,hka'⟩,hp.𝒵,hp.pos⟩
  obtain ⟨Nt,hNt⟩ := ht P ⟨by omega,⟨hp.κ.1,hkt'⟩,hp.𝒵,hp.pos⟩ Cs hCs
  obtain ⟨Np,hNp⟩ := lp_absorb (3/pad) (-xT) (by norm_num [xT,eta])
  obtain ⟨Nl,hNl⟩ := lngC_late_block P ⟨hp.κ.1,hk0⟩ (by omega) C hC
  refine ⟨Na+Nt+Np+Nl,?_⟩
  intro E hζE hT N hn hN R Z te g D hov hD H hh n t hpre
  have hζD : D.ζ = ζ := by rw [hov.eq]; exact hζE
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hN₀ := zero_lt_one.trans_le hN₁
  have hpad : D.tf < pad := by
    have ht' : 0 < sc xT N := Real.rpow_pos_of_pos hN₀ _
    have h := mul_le_mul_of_nonneg_right (hNp N (by omega)) ht'.le
    change 3 / pad * sc xT N ≤ (N : ℝ) ^ (-xT) * (N : ℝ) ^ xT at h
    rw [← Real.rpow_add hN₀, neg_add_cancel, Real.rpow_zero, div_mul_eq_mul_div,
      div_le_iff₀ hD.data.pad_pos, one_mul] at h
    exact hD.physical.range.2.trans_lt (by linarith)
  have hreg : lngC_Regular D H C := by
    intro u hu i hi
    obtain ⟨h₁,h₂,_,h₃⟩ := hNa E.f N (by omega) hN D hζD hD H hh u hu i hi
    exact ⟨h₁,h₂,fun h x hx h' => (h₃ h x hx h').2⟩
  obtain ⟨Q,hQ,htubes⟩ := hNt E hζE hT N (by omega) hN R Z te g D hov hD H hh n t hpre
  exact hNl N (by omega) hN D H hD hpad hh t ⟨hpre.1.2.1,hpre.1.2.2.1⟩
    Q hQ mt (by omega) htubes hreg

end ChaosF.Proofs
