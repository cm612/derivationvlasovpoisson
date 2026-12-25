module
public import ChaosF.Section4.Proofs.ContactIntegrability
public import ChaosF.Section4.Proofs.ContactJumpPrice

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Filter Classical
set_option backward.isDefEq.respectTransparency false

theorem contact_price_eq {N : ℕ} (P : Work.Pars) (hε : 0<P.ε) (Z : Config N) (i j : Fin N) :
    Work.s P N^2*Sparse.mu (‖(Z i).1-(Z j).1‖/P.ε) = contactPrice P.ε Z i j := by
  unfold Work.s contactPrice
  rw [Real.sq_sqrt (div_nonneg (by unfold RepulsiveChaos.charge; positivity) hε.le)]

/-- Integrate the free Hessian derivative against the pair price; values
of the derivative at the finitely many switch times are immaterial. -/
theorem contact_transport_price_bound {N : ℕ} (P : Work.Pars) (hε : 0<P.ε)
    (U : Finset (Fin N)) (γ : ℝ→Config N) (g : ℝ→Phase→ℝ) (tf D : ℝ) (htf : 0≤tf)
    (J : Finset ℝ)
    (hPint : IntervalIntegrable (contactPriceSum P.ε U γ) volume 0 tf)
    (hD : ∀ u∈Icc 0 tf,u∉J → ∀ l∈U,‖Work.DHg g u (γ u l).1 (γ u l).2‖≤D) :
    Work.pairs (Sparse.members U (fun _=>0)) tf (fun u i l=>
      Work.s P N^2*Sparse.mu (‖(γ u i).1-(γ u l).1‖/P.ε)*‖Work.DHg g u (γ u l).1 (γ u l).2‖)
      ≤ D*(∫ u in (0:ℝ)..tf,contactPriceSum P.ε U γ u) := by
  rw [← intervalIntegral.integral_const_mul]
  unfold Work.pairs
  let f := fun u=>∑ i∈U,∑ l∈U.filter (fun l=>i<l),
    contactPrice P.ε (γ u) i l*‖Work.DHg g u (γ u l).1 (γ u l).2‖
  have he : (∫ u in (0:ℝ)..tf,∑ i∈Sparse.members U (fun _=>0) u,
      ∑ l∈(Sparse.members U (fun _=>0) u).filter (fun l=>i<l),
      Work.s P N^2*Sparse.mu (‖(γ u i).1-(γ u l).1‖/P.ε)*‖Work.DHg g u (γ u l).1 (γ u l).2‖) =
    ∫ u in (0:ℝ)..tf,f u := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le htf] at hu
    simp [f,Sparse.members,hu.1,contact_price_eq P hε]
  rw [he,intervalIntegral.integral_of_le htf,intervalIntegral.integral_of_le htf]
  apply integral_mono_of_nonneg
  · exact ae_of_all _ fun u=>Finset.sum_nonneg fun i _=>Finset.sum_nonneg fun l _=>
      mul_nonneg (contact_price_nonneg P.ε hε (γ u) i l) (norm_nonneg (Work.DHg g u (γ u l).1 (γ u l).2))
  · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le htf).mp (hPint.const_mul D)
  · have hnull : ∀ᵐ u ∂(volume : Measure ℝ),u∉J := by
      rw [ae_iff]
      simpa using (J.finite_toSet.measure_zero (μ:=volume))
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae hnull] with u hu hj
    have hu' : u∈Icc 0 tf := Ioc_subset_Icc_self hu
    unfold f contactPriceSum
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i hi
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro l hl
    rw [mul_comm D]
    exact mul_le_mul_of_nonneg_left (hD u hu' hj l (Finset.mem_filter.mp hl).1)
      (contact_price_nonneg P.ε hε (γ u) i l)

/-- A single sel:signed application, with the uniform signed scalar
inequality supplied explicitly as input, gives the two price terms and
the jump charge for the fixed set. No open theorem is used here. -/
theorem contact_signed_budget {N : ℕ} (ζ : ℝ→ℝ) (P : Work.Pars) (hε : 0<P.ε)
    (U : Finset (Fin N)) (γ : ℝ→Config N) (g : ℝ→Phase→ℝ)
    (tf D C B : ℝ) (htf : 0≤tf) (hC : 0≤C) (J : Finset ℝ)
    (hJ : ∀ u∈J,u∈Icc 0 tf) (hcard : (U.card:ℝ)≤P.k)
    (hPint : IntervalIntegrable (contactPriceSum P.ε U γ) volume 0 tf)
    (hD : ∀ u∈Icc 0 tf,u∉J → ∀ l∈U,‖Work.DHg g u (γ u l).1 (γ u l).2‖≤D)
    (hSigned : |Work.Zv ζ P U (fun _=>0) γ tf g| ≤ B+C*(
      Work.pairs (Sparse.members U (fun _=>0)) tf (fun u i l=>
        Work.s P N^2*Sparse.mu (‖(γ u i).1-(γ u l).1‖/P.ε)*‖Work.DHg g u (γ u l).1 (γ u l).2‖) +
      ∑ u∈J,∑ i∈Sparse.members U (fun _=>0) u,∑ l∈(Sparse.members U (fun _=>0) u).filter (fun l=>i<l),
        Work.s P N^2*Sparse.mu (‖(γ u i).1-(γ u l).1‖/P.ε)*‖Work.jump g u (γ u l).1 (γ u l).2‖))
    :
    |Work.Zv ζ P U (fun _=>0) γ tf g| ≤ B+C*(
      D*(∫ u in (0:ℝ)..tf,contactPriceSum P.ε U γ u) +
      Work.s P N^2*P.k*∑ u∈J,∑ l∈U,‖Work.jump g u (γ u l).1 (γ u l).2‖) := by
  have hT := contact_transport_price_bound P hε U γ g tf D htf J hPint hD
  have he : (∑ u∈J,∑ i∈Sparse.members U (fun _=>0) u,
      ∑ l∈(Sparse.members U (fun _=>0) u).filter (fun l=>i<l),
        Work.s P N^2*Sparse.mu (‖(γ u i).1-(γ u l).1‖/P.ε)*‖Work.jump g u (γ u l).1 (γ u l).2‖) =
      ∑ u∈J,∑ i∈U,∑ l∈U.filter (fun l=>i<l),
        Work.s P N^2*Sparse.mu (‖(γ u i).1-(γ u l).1‖/P.ε)*‖Work.jump g u (γ u l).1 (γ u l).2‖ := by
    apply Finset.sum_congr rfl
    intro u hu
    simp [Sparse.members,(hJ u hu).1]
  rw [he] at hSigned
  exact hSigned.trans (add_le_add_right (mul_le_mul_of_nonneg_left
    (add_le_add hT (contact_work_jump_bound P hε U γ g J hcard)) hC) _)

end ChaosF.Proofs
