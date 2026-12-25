module

public import ChaosF.Section9.Proofs.LngBInhData
public import ChaosF.Section9.Proofs.LngBSubsystem
public import ChaosF.Section3.Proofs.MkWork
public import ChaosF.Section9.Proofs.LngAClosed

/-! # Part F, Section 9: work and regularity data for the long prefix (L10058–10272) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9 Set MeasureTheory Classical

theorem lngB_inh_given {N : ℕ} (hN : 2 ≤ N) {T pad : ℝ} {f : ℝ → Phase → ℝ}
    (D : Block N) (hD : Physical D T pad f) (H : Entries N) (n : ℕ) {t : ℝ}
    (ht : t ∈ Icc 0 D.tf) (C Λ C₀ : ℝ) (m : ℕ) (hm : 3 ≤ m)
    (hd : Work.Data D.ζ (lngB_inh_par D) (1 / 10000) C₀ 3 (before D H n) (entry D H) D.γ t)
    (hw : Work.FixedBounds D.ζ (lngB_inh_par D) (before D H n) D.γ t Λ)
    (hΛ : Λ ≤ C * logScale N ^ m) (he : extU D H n t ≤ C * (D.k * sc xT N)) :
    let A := before D H n
    let Q := par D
    (∀ u ∈ Icc 0 t, ∀ V c, Q.IsSize N V → V ≤ Q.R1 N → Sparse.IsLattice V c →
      ((Sparse.near (A \ Sparse.members A (entry D H) u) Q.H 0 u (10 * V) c (D.γ u)).card : ℝ) ≤
        C * Q.crowd N V) →
    (∀ (l : ℕ) V c, Q.IsSize N V → Q.R1 N / logScale N ^ 5 < V → Sparse.IsLattice V c →
      ∀ u ∈ Icc 0 t, u ∈ Icc (l * Q.HV N V) (l * Q.HV N V + Q.HV N V) →
      ((Sparse.near (A \ Sparse.members A (entry D H) u) (Q.HV N V) (l * Q.HV N V) u
        (Sparse.bigRadius N V) c (D.γ u)).card : ℝ) ≤ C * Q.crowd N V) →
    Sparse.Given D.ζ Q A (entry D H) D.γ (lngB_exterior D A) t C m := by
  intro A Q hr₁ hr₂
  have hs := lngB_subsystem hN D hD A ht
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hpoly (i : Fin N) (_hi : i ∈ A) (u : ℝ) (hu : u ∈ Icc 0 t) :
      ‖D.γ u i‖ ≤ (N : ℝ) ^ (m : ℝ) :=
    (hd.box i u hu).trans (Real.rpow_le_rpow_of_exponent_le hn1 (by exact_mod_cast hm))
  have hsub : Icc 0 t ⊆ Icc 0 D.tf := Icc_subset_Icc_right ht.2
  have hi₁ : IntervalIntegrable (fun u => ∑ i ∈ A, ‖lngB_exterior D A u i‖) volume 0 t :=
    (continuousOn_finsetSum _ fun i hi => (hs.exterior i hi).norm).intervalIntegrable_of_Icc ht.1
  have hi₂ : IntervalIntegrable (fun u => ∑ i ∈ A, ∑ j ∈ Finset.univ.filter
      (fun j => j ∉ A), D.F u i j) volume 0 t :=
    (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      (lngA_phys_F D hD hN i j).mono hsub).intervalIntegrable_of_Icc ht.1
  have hext : (∫ u in (0 : ℝ)..t, ∑ i ∈ A, ‖lngB_exterior D A u i‖) ≤ C * Q.k * Q.H := by
    have h := intervalIntegral.integral_mono_on ht.1 hi₁ hi₂
      (fun u _ => Finset.sum_le_sum fun i hi => lngB_ext_point D A u i hi)
    exact h.trans (he.trans_eq (by change C * (D.k * sc xT N) = C * D.k * sc xT N; ring))
  obtain ⟨hfast, hwork, htriple⟩ :=
    mw_three (lngB_inh_par D) D.ζ A D.γ t Λ (C * logScale N ^ m) hw hd.pos.2.1 hd.pos.1.le hΛ
  exact ⟨hs, hd.card, hpoly, hext, hfast, hwork, htriple, hr₁, hr₂⟩

#print axioms lngB_inh_given

end ChaosF.Proofs
