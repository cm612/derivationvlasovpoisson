module
public import ChaosF.Section7.Proofs.SignedIncrQBound
public import ChaosF.Section7.Proofs.SignedIncrVelocityRow

@[expose] public section
namespace ChaosF.S7
open Set S6 ChaosF.Proofs

/-- The actual clipped velocity displacement has the same two
endpoint row budgets as the positional impulse, in time units tau. -/
theorem signed_incr_Q_velocity_bound {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (h : F.Setup L.I.a P Bs T pad Cf cf N) (hP : F.P.Ok)
    {Λ : ℝ} (hL : L.Ok F Λ) (hOut : L.Outer)
    (Zh : Config N) (ξ₀ ξ : Fin N → Pos) (hξ₀ : ∀ k, ‖ξ₀ k‖≤1) (hξ : ∀ k, ‖ξ k‖≤1)
    (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2) (hΓ : 250/gz 2 N ≤ 1)
    (hsmall : 2*(1+Real.exp (max 1 Cf))*scTau N*T0 L ≤ scRf N)
    (i j : Fin N) (hm : 0 < F.mult L.I.a (shift Zh ξ₀) i j)
    (t : ℝ) (ht : t∈Icc L.I.b L.T') :
    let Z := shift Zh ξ
    let U := Uhat F L χ Zh Z
    let C := 216*max 0 (Bs 1)*(1+Real.exp (max 1 Cf))
    scTau N*‖signedIncrShiftVel (F:=F) L U Z i j t‖ ≤ C*dprime F L χ Zh i j ∧
    scTau N*‖signedIncrShiftVel (F:=F) L U Z j i t‖ ≤ C*dprime F L χ Zh j i ∧
    scTau N*‖signedIncrShiftVel (F:=F) L U Z i j t-signedIncrShiftVel (F:=F) L U Z j i t‖ ≤ C*(dprime F L χ Zh i j+dprime F L χ Zh j i) := by
  let Z := shift Zh ξ
  let U := Uhat F L χ Zh Z
  let A := 1+Real.exp (max 1 Cf)
  let C := 216*max 0 (Bs 1)*A
  have hA : 0≤A := by unfold A; positivity
  have hR := (coarse_scale_bounds N h.two).1
  have hτ : 0 ≤ scTau N := by unfold scTau powScale; positivity
  have hcap : 0 ≤ T0 L := by unfold T0 scGam powScale Restart.sq; positivity
  have hJ (k : Fin N) : ‖Jhat F L χ Zh k‖≤T0 L :=
    (signed_rproj_norm _ hcap _).trans_le (min_le_left _ _)
  have hu (k : Fin N) (u : ℝ) (hu : u ∈ Icc L.I.b t) :
      ‖U k u‖ ≤ A*scTau N*‖Jhat F L χ Zh k‖ :=
    (signed_incr_pinc_propagation L P Bs T pad Cf cf h hL hOut (Z k) (Jhat F L χ Zh k)
      u ⟨hu.1,hu.2.trans ht.2⟩).1
  have hS : Icc L.I.b t ⊆ Icc F.α F.θ :=
    (Icc_subset_Icc le_rfl ht.2).trans (signed_suffix_subset hL)
  have ha : L.I.a∈Icc 0 F.E.T := ⟨h.ok.start.trans h.mem.1,h.mem.2.trans h.ok.stop⟩
  have hb : L.I.b∈Icc 0 F.E.T :=
    ⟨ha.1.trans hL.order,hL.suffix.trans (hL.stop.trans h.ok.stop)⟩
  have hcont (k : Fin N) : ContinuousOn (U k) (Icc L.I.b t) := by
    have hex : Continuous (fun u => signedUext F L Z (Jhat F L χ Zh) k u) :=
      (signedUext_continuous F L h.env k).comp ((continuous_const (y := (Z, Jhat F L χ Zh))).prodMk continuous_id)
    apply hex.continuousOn.congr
    intro u hu'
    have htime : u∈Icc 0 F.E.T := ⟨hb.1.trans hu'.1,hu'.2.trans (ht.2.trans (hL.stop.trans h.ok.stop))⟩
    simp [U,signedUext,Uhat,pinc,predFlowExt_eq F hb ha,predFlowExt_eq F htime hb]
  have hclose (i k : Fin N) (u : ℝ) (hs : u∈Icc L.I.b t) :
      ‖(F.rel L.I.a Z i k u).1-(F.rel L.I.a Zh i k u).1‖ ≤ 5*scRf N ∧
      ‖(F.rel L.I.a Z i k u).1+U i u-U k u-(F.rel L.I.a Zh i k u).1‖ ≤ 5*scRf N := by
    have hnear : ‖(F.rel L.I.a Z i k u).1-(F.rel L.I.a Zh i k u).1‖ ≤ 4*scRf N :=
      (norm_fst_le _).trans (nc_shift_bound L.I.a P Bs T pad Cf cf h hexp Zh ξ hξ i k u (hS hs))
    have hΔ : ‖U i u-U k u‖ ≤ scRf N := by
      refine (norm_sub_le _ _).trans ((add_le_add
        ((hu i u hs).trans (mul_le_mul_of_nonneg_left (hJ i) (mul_nonneg hA hτ)))
        ((hu k u hs).trans (mul_le_mul_of_nonneg_left (hJ k) (mul_nonneg hA hτ)))).trans ?_)
      exact (show A*scTau N*T0 L + A*scTau N*T0 L = 2*A*scTau N*T0 L by ring).le.trans hsmall
    constructor
    · exact hnear.trans (by linarith)
    · have he : (F.rel L.I.a Z i k u).1+U i u-U k u-(F.rel L.I.a Zh i k u).1 =
          ((F.rel L.I.a Z i k u).1-(F.rel L.I.a Zh i k u).1)+(U i u-U k u) := by abel
      rw [he]
      exact (norm_add_le _ _).trans ((add_le_add hnear hΔ).trans_eq (by ring))
  have hi (k) (hk : k∈(Finset.univ.erase i).erase j) :=
    (signed_incr_uncapped_from_gate L Zh ξ₀ P Bs T pad Cf cf h hP hL hexp hξ₀ hR hΓ i j hm k hk).1
  have hj (k) (hk : k∈(Finset.univ.erase j).erase i) := by
    exact (signed_incr_uncapped_from_gate L Zh ξ₀ P Bs T pad Cf cf h hP hL hexp hξ₀ hR hΓ i j hm k
      (by simpa only [Finset.mem_erase, and_left_comm] using hk)).2
  have h₁ := signed_incr_shift_velocity_row L χ P Bs T pad Cf cf h hL Zh Z i j t A 5 hA (by norm_num)
    ht hR hu hcont (fun k _ u hs => hclose i k u hs) hi
  have h₂ := signed_incr_shift_velocity_row L χ P Bs T pad Cf cf h hL Zh Z j i t A 5 hA (by norm_num)
    ht hR hu hcont (fun k _ u hs => hclose j k u hs) hj
  change scTau N*‖signedIncrShiftVel (F:=F) L U Z i j t‖ ≤ C*dprime F L χ Zh i j ∧
    scTau N*‖signedIncrShiftVel (F:=F) L U Z j i t‖ ≤ C*dprime F L χ Zh j i ∧
    scTau N*‖signedIncrShiftVel (F:=F) L U Z i j t-signedIncrShiftVel (F:=F) L U Z j i t‖ ≤ C*(dprime F L χ Zh i j+dprime F L χ Zh j i)
  have h₁' : scTau N*‖signedIncrShiftVel (F:=F) L U Z i j t‖ ≤ C*dprime F L χ Zh i j := by
    unfold C
    norm_num at h₁
    exact h₁
  have h₂' : scTau N*‖signedIncrShiftVel (F:=F) L U Z j i t‖ ≤ C*dprime F L χ Zh j i := by
    unfold C
    norm_num at h₂
    exact h₂
  refine ⟨h₁',h₂',?_⟩
  refine (mul_le_mul_of_nonneg_left (norm_sub_le _ _) hτ).trans ?_
  rw [mul_add]
  exact (add_le_add h₁' h₂').trans_eq (by ring)

end ChaosF.S7
