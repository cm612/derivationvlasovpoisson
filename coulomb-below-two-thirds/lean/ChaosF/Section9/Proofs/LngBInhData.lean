module

public import ChaosF.Section9.Proofs.LngBInhAcc
public import ChaosF.Section9.Proofs.LngBInhScale
public import ChaosF.Section9.Proofs.LngBInhBox
public import ChaosF.Section3.Proofs.VisitCounts

/-! # Work data from the two long exterior cutoffs and the occupation estimate -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc eW)
open S9 Set

noncomputable def lngB_inh_par {N : ℕ} (D : Block N) : Work.Pars :=
  ⟨sc eW N, D.ε, D.k, (N:ℝ) ^ (1/2:ℝ), (N:ℝ) ^ (8/1000:ℝ)⟩

lemma lngB_inh_sys {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ} {D : Block N}
    (hD : Physical D T pad f) {t : ℝ} (ht : t ≤ D.tf) :
    Sparse.IsSystem D.ζ D.ε Finset.univ 0 t D.γ (fun _ _ => 0) := by
  have hsub : Icc (0:ℝ) t ⊆ Icc 0 D.tf := Icc_subset_Icc_right ht
  have h := hD.system
  exact ⟨fun u hu i hi j hj hij => h.distinct u (hsub hu) i hi j hj hij,
    fun i hi u hu => (h.position i hi u (hsub hu)).mono hsub,
    fun i hi u hu => (h.velocity i hi u (hsub hu)).mono hsub,
    fun i _ => continuousOn_const⟩

theorem lngB_inh_data (P : Pm) (hCR : 1 ≤ P.CR) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}
      (D : Block N), Ready P D T pad Cf cf f → ∀ H : Entries N, IsHistory D H →
      ∀ n t, Current D H n t → ((before D H n).card:ℝ) ≤ D.k →
      ∀ C : ℝ, 0 < C → extU D H n t ≤ C * (D.k * sc xT N) →
        extB D H t ≤ C * (D.k * sc xT N) →
        (∀ i ∈ before D H n, ∀ a ∈ Icc 0 t, ∀ b ∈ Icc a t,
          (∫ u in a..b, ∑ j ∈ Finset.univ.filter (fun j => j ∉ before D H n),
            ((1 + D.r u i j / D.ε)^3)⁻¹) ≤
          C * (logScale N ^ 4 * (b-a) + (N:ℝ) ^ (8/1000:ℝ) * (D.ε / sc eW N))) →
        Work.Data D.ζ (lngB_inh_par D) (1/10000) C 3 (before D H n) (entry D H) D.γ t := by
  obtain ⟨Ns,hs⟩ := lngB_inh_scale P.CR hCR
  obtain ⟨Nb,hb⟩ := lngB_inh_box
  refine ⟨max Ns Nb,?_⟩
  intro N hn hN T pad Cf cf f D hR H hh n t ht hk C hC hU hB hout
  have hD := hR.physical
  obtain ⟨hsmall,hhorizon,hkTh,houtsmall⟩ :=
    hs N (by omega) hN D hD.beta hR.k_low hR.k_up
  have hn₁ : (1:ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hk₁ : 1 ≤ D.k :=
    le_trans (Real.one_le_rpow hn₁ (by norm_num [eta]) : 1 ≤ likelihoodScale N) hR.k_low
  have hw : 0 < sc eW N := Real.rpow_pos_of_pos (by linarith : (0:ℝ) < N) _
  have hT : sc xT N ≤ sc eW N :=
    Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num [xT,eW,eta])
  have hcost : C * (D.k * sc xT N) ≤ C * D.k * sc eW N := by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_left hT (mul_nonneg hC.le (by linarith))
  obtain ⟨hu,hb'⟩ := lngB_inh_acc hN D hD H hh ht
  have he : 0 < D.ε := block_eps_pos D hN
  obtain ⟨hβ₁,hβ₂⟩ := hD.beta
  refine ⟨⟨hw, he, hk₁, Real.rpow_nonneg (Nat.cast_nonneg _) _⟩, ?_, hk, hsmall,
    ⟨ht.2.1,ht.2.2.1.trans (hD.range.2.trans hhorizon),hkTh,le_rfl⟩,
    lngB_inh_sys hD ht.2.2.1, ?_, hu.trans (hU.trans hcost), hb'.trans (hB.trans hcost),
    hout,houtsmall⟩
  · refine ⟨Real.rpow_le_rpow_of_exponent_le hn₁ ?_,
      Real.rpow_le_rpow_of_exponent_le hn₁ ?_, Real.rpow_le_rpow_of_exponent_le hn₁ ?_,
      Real.rpow_le_one_of_one_le_of_nonpos hn₁ ?_⟩
    · norm_num [eW, eta]
    · norm_num [eW, eta]
    · push_cast
      linarith
    · linarith
  · intro i u hu'
    simpa using hb N (by omega) hN D P hR i u (Icc_subset_Icc_right ht.2.2.1 hu')

end ChaosF.Proofs
