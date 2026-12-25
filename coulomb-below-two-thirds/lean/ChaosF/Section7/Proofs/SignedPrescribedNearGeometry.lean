module
public import ChaosF.Section7.Proofs.SignedPrescribedColour
public import ChaosF.Section7.Proofs.SignedTrimmedFibreGeometry

@[expose] public section
namespace ChaosF.S7
open Set S6

/-- On any completion matching the first-colour marks, a selected
uncut incidence bound transfers to the literal trimmed fibre weights.
Outside-colour marks can be replaced by zero when testing this bound. -/
theorem signed_prescribed_near_geometry {F : Pred} {N m : ℕ} (L : Restart N)
    (c : Fin N → Bool) (v : {i // c i=true} → Phase)
    (Z : Config N) (hv : ∀ i, v i=Z i.val) (exc : Finset (Fin N))
    (w w' : (Fin (m+1) → Fin N) → (Fin (m+1) → Phase) → ℝ)
    (hw : ∀ t, 0 ≤ w t (Z ∘ t)) (hw' : ∀ t, 0 ≤ w' t (Z ∘ t) ∧ w' t (Z ∘ t) ≤ w t (Z ∘ t))
    (hzero : ∀ t, t 0∈exc → w' t (Z ∘ t)=0)
    (z : Phase) (r u l W D : ℝ) (hr : 0≤r) (hu : 0≤u) (hl : 0≤l) (hW : 0≤W) :
    open Classical in
    let π := fun i => ∑ t∈Finset.univ.filter (fun t : Fin (m+1) → Fin N => Function.Injective t),
      if t 0=i then w t (Z ∘ t) else 0
    let x := signedColourMarks c v
    let π' := signedColourPlacement c w' x
    let H := Finset.univ.filter (fun i =>
      ∃ t∈Icc L.I.a (L.I.a+L.I.h),
        ‖(F.E.φ t L.I.a z).1-(F.E.φ t L.I.a (Z i)).1‖≤3*r ∧
        ‖(F.E.φ t L.I.a z).2-(F.E.φ t L.I.a (Z i)).2‖≤3*u)
    (∑ i∈H \ exc, π i) ≤ 2*(W*(l*(2*(3*r))^2*(2*(3*u))*min 1 ((2*(3*u))^3))+D) →
      (∑ i∈Finset.univ.filter (fun i =>
        ∃ t∈Icc L.I.a (L.I.a+L.I.h),
          ‖(F.E.φ t L.I.a (x i)).1-(F.E.φ t L.I.a z).1‖≤3*r ∧
          ‖(F.E.φ t L.I.a (x i)).2-(F.E.φ t L.I.a z).2‖≤3*u), π' i) ≤
        (93312*W)*(l*r^2*u*min 1 (u^3))+2*D := by
  classical
  dsimp only
  intro hBound
  obtain ⟨hπ,hπ',hz⟩ := signed_prescribed_colour_bounds c v Z hv exc w w' hw hw' hzero
  have he (i) (hi : c i=true) : signedColourMarks c v i=Z i := by
    rw [signedColourMarks,dif_pos hi]
    exact hv _
  exact signed_trimmed_fibre_geometry (F:=F) L Z (signedColourMarks c v)
    (fun i => c i=true) he exc _ _ hπ (fun i => (hπ' i).2) hz z r u l W D hr hu hl hW hBound

end ChaosF.S7
