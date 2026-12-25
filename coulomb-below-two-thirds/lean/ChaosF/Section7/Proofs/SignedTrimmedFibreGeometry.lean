module
public import ChaosF.Section7.Proofs.SignedCutColourTubes

@[expose] public section
namespace ChaosF.S7
open Set S6

/-- In the trimmed receiver fibre, the incidence coefficient used by
the near envelope is at most the unscaled tree mass multiplied by the
universal enlargement factor. The additive incidence cost is (2D). -/
theorem signed_trimmed_fibre_geometry {F : Pred} {N : ℕ} (L : Restart N)
    (Z Z' : Config N) (p : Fin N → Prop) (hAgree : ∀ i, p i → Z' i = Z i)
    (exc : Finset (Fin N)) (π π' : Fin N → ℝ)
    (hπ : ∀ i, 0 ≤ π i) (hπ' : ∀ i, π' i ≤ π i)
    (hzero : ∀ i, ¬ (p i ∧ i ∉ exc) → π' i = 0)
    (z : Phase) (r u l W D : ℝ) (hr : 0 ≤ r) (hu : 0 ≤ u) (hl : 0 ≤ l) (hW : 0 ≤ W) :
    open Classical in
    let H := fun Z₀ : Config N => Finset.univ.filter (fun i =>
      ∃ t∈Icc L.I.a (L.I.a+L.I.h),
        ‖(F.E.φ t L.I.a z).1-(F.E.φ t L.I.a (Z₀ i)).1‖≤3*r ∧
        ‖(F.E.φ t L.I.a z).2-(F.E.φ t L.I.a (Z₀ i)).2‖≤3*u)
    (∑ i∈H Z \ exc, π i) ≤ 2*(W*(l*(2*(3*r))^2*(2*(3*u))*min 1 ((2*(3*u))^3))+D) →
      (∑ i∈Finset.univ.filter (fun i =>
        ∃ t∈Icc L.I.a (L.I.a+L.I.h),
          ‖(F.E.φ t L.I.a (Z' i)).1-(F.E.φ t L.I.a z).1‖≤3*r ∧
          ‖(F.E.φ t L.I.a (Z' i)).2-(F.E.φ t L.I.a z).2‖≤3*u), π' i) ≤
        (93312*W)*(l*r^2*u*min 1 (u^3))+2*D := by
  classical
  dsimp only
  intro hcut
  simp_rw [norm_sub_rev (a := (F.E.φ _ L.I.a z).1),
    norm_sub_rev (a := (F.E.φ _ L.I.a z).2)] at hcut
  refine (signed_cut_colour_tube_le (F:=F) L Z Z' p hAgree exc π π' hπ hπ' hzero z
    (3*r) (3*u)).trans (hcut.trans ?_)
  have h := signed_triple_tube_factor r u hr hu
  calc
    _ = (2*W*l)*((2*(3*r))^2*(2*(3*u))*min 1 ((2*(3*u))^3))+2*D := by ring
    _ ≤ (2*W*l)*(46656*(r^2*u*min 1 (u^3)))+2*D :=
      add_le_add (mul_le_mul_of_nonneg_left h (by positivity : 0≤2*W*l)) le_rfl
    _ = _ := by ring

end ChaosF.S7
