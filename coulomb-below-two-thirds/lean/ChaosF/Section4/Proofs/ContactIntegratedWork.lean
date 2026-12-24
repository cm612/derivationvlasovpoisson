module
public import ChaosF.Section4.Proofs.ContactErrorBound
public import ChaosF.Section4.Proofs.ContactWindowSum
public import ChaosF.Section4.Proofs.ContactExterior

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical
set_option backward.isDefEq.respectTransparency false

noncomputable def contactVPart {N : ℕ} (ζ : ℝ→ℝ) (ε : ℝ) (U : Finset (Fin N))
    (γ : ℝ→Config N) (g : ℝ→Phase→ℝ) (u : ℝ) : ℝ :=
  ∑ i∈U,∑ j∈U.filter (fun j=>i<j),
    (Work.Ag g u (γ u j).1 (γ u i).2-Work.Ag g u (γ u j).1 (γ u j).2) (contactPairForce ζ ε (γ u) i j)

noncomputable def contactXPart {N : ℕ} (ζ : ℝ→ℝ) (ε : ℝ) (U : Finset (Fin N))
    (γ : ℝ→Config N) (g : ℝ→Phase→ℝ) (u : ℝ) : ℝ :=
  ∑ i∈U,∑ j∈U.filter (fun j=>i<j),
    (Work.Ag g u (γ u i).1 (γ u i).2-Work.Ag g u (γ u j).1 (γ u i).2) (contactPairForce ζ ε (γ u) i j)

noncomputable def contactEPart {N : ℕ} (ζ : ℝ→ℝ) (ε : ℝ) (U : Finset (Fin N))
    (γ : ℝ→Config N) (g : ℝ→Phase→ℝ) (u : ℝ) : ℝ :=
  ∑ i∈U,Work.Ag g u (γ u i).1 (γ u i).2 (Work.acc ζ ε U (γ u) i)

noncomputable def contactFullPart {N : ℕ} (ζ : ℝ→ℝ) (ε : ℝ) (U : Finset (Fin N))
    (γ : ℝ→Config N) (g : ℝ→Phase→ℝ) (u : ℝ) : ℝ :=
  ∑ i∈U,Work.Ag g u (γ u i).1 (γ u i).2
    (charge N • ∑ j∈Finset.univ.erase i,coreForce ζ ε ((γ u i).1-(γ u j).1))

noncomputable def contactPriceSum {N : ℕ} (ε : ℝ) (U : Finset (Fin N)) (γ : ℝ→Config N) (u : ℝ) :=
  ∑ i∈U,∑ j∈U.filter (fun j=>i<j),contactPrice ε (γ u) i j

noncomputable def contactExtSum {N : ℕ} (ζ : ℝ→ℝ) (ε : ℝ) (U : Finset (Fin N)) (γ : ℝ→Config N) (u : ℝ) :=
  ∑ i∈U,‖Work.acc ζ ε U (γ u) i‖

/-- The integral of the velocity part is precisely the signed work node,
using the fixed set as the growing set with zero entry times. -/
theorem contact_vpart_eq {N : ℕ} (ζ : ℝ→ℝ) (P : Work.Pars) (U : Finset (Fin N))
    (γ : ℝ→Config N) (g : ℝ→Phase→ℝ) (tf : ℝ) (htf : 0≤tf) :
    (∫ u in (0:ℝ)..tf,contactVPart ζ P.ε U γ g u) =
      Work.Zv ζ P U (fun _=>0) γ tf g := by
  unfold Work.Zv Work.pairs
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le htf] at hu
  simp [contactVPart,contactPairForce,Sparse.members,hu.1]

/-- Integrated scalar work is bounded by the signed scalar estimate plus
the spatial-pair price and external impulse. Integrability is explicit,
so the lemma applies equally to smooth and finitely switched tests. -/
theorem contact_integrated_work {N : ℕ} (ζ : ℝ→ℝ) (hζ : Cutoff ζ) (P : Work.Pars) (hε : 0<P.ε)
    (U : Finset (Fin N)) (γ : ℝ→Config N) (g : ℝ→Phase→ℝ)
    (tf A X : ℝ) (htf : 0≤tf) (hX : 0≤X)
    (hVint : IntervalIntegrable (contactVPart ζ P.ε U γ g) volume 0 tf)
    (hXint : IntervalIntegrable (contactXPart ζ P.ε U γ g) volume 0 tf)
    (hEint : IntervalIntegrable (contactEPart ζ P.ε U γ g) volume 0 tf)
    (hPint : IntervalIntegrable (contactPriceSum P.ε U γ) volume 0 tf)
    (hFint : IntervalIntegrable (contactExtSum ζ P.ε U γ) volume 0 tf)
    (hA : ∀ u∈Icc 0 tf,∀ i∈U, ‖Work.Ag g u (γ u i).1 (γ u i).2‖≤A)
    (hLip : ∀ u∈Icc 0 tf,∀ i∈U,∀ j∈U,
      ‖Work.Ag g u (γ u i).1 (γ u i).2-Work.Ag g u (γ u j).1 (γ u i).2‖≤X*‖(γ u i).1-(γ u j).1‖) :
    (∫ u in (0:ℝ)..tf,contactFullPart ζ P.ε U γ g u) ≤
      |Work.Zv ζ P U (fun _=>0) γ tf g| +
      8*X*(∫ u in (0:ℝ)..tf,contactPriceSum P.ε U γ u) +
      A*(∫ u in (0:ℝ)..tf,contactExtSum ζ P.ε U γ u) := by
  have he : (∫ u in (0:ℝ)..tf,contactFullPart ζ P.ε U γ g u) =
      (∫ u in (0:ℝ)..tf,contactVPart ζ P.ε U γ g u) +
      (∫ u in (0:ℝ)..tf,contactXPart ζ P.ε U γ g u) +
      ∫ u in (0:ℝ)..tf,contactEPart ζ P.ε U γ g u := by
    rw [← intervalIntegral.integral_add hVint hXint,
      ← intervalIntegral.integral_add (hVint.add hXint) hEint]
    apply intervalIntegral.integral_congr
    intro u hu
    exact contact_full_work_split ζ P.ε (γ u) U g u
  have hXX : (∫ u in (0:ℝ)..tf,contactXPart ζ P.ε U γ g u) ≤
      8*X*(∫ u in (0:ℝ)..tf,contactPriceSum P.ε U γ u) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on htf hXint (hPint.const_mul _)
    intro u hu
    exact (le_abs_self _).trans (contact_spatial_error_bound ζ hζ P.ε hε U (γ u) g u X hX (hLip u hu))
  have hEE : (∫ u in (0:ℝ)..tf,contactEPart ζ P.ε U γ g u) ≤
      A*(∫ u in (0:ℝ)..tf,contactExtSum ζ P.ε U γ u) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on htf hEint (hFint.const_mul _)
    intro u hu
    exact (le_abs_self _).trans (contact_exterior_error_bound ζ P.ε U (γ u) g u A (hA u hu))
  rw [he,contact_vpart_eq ζ P U γ g tf htf]
  linarith [le_abs_self (Work.Zv ζ P U (fun _=>0) γ tf g)]

end ChaosF.Proofs
