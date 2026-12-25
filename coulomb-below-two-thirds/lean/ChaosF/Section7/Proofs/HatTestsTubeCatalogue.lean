module

public import ChaosF.Section7.Proofs.HatTestsTubeTransfer
public import ChaosF.Section7.Proofs.HatTestsTubeVol

/-! # Keep the receiver test physical while charging the hatted mark -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Classical
open scoped ENNReal

def hatTubeErosion (N : ℕ) (U : Set Phase) : Set Phase :=
  {z | ∀ η : Pos, ‖η‖ ≤ 1 → (z.1+scRf N • η,z.2) ∈ U}

theorem hat_tube_of_erosion {N : ℕ} (U : Set Phase) (Zh : Config N)
    (ξ : Fin N → Pos) (i : Fin N) (hξ : ‖ξ i‖ ≤ 1) :
    shift Zh ξ i ∈ hatTubeErosion N U → Zh i ∈ U := by
  intro h
  have H := h (ξ i) hξ
  simpa only [shift, sub_add_cancel,Prod.mk.eta] using H

/-- A physical tube hit is contained in the erosion of a member of the
ordinary catalogue at triple radius and velocity. No measurable
selection of a catalogue element or erosion is needed. -/
theorem hat_tests_tube_catalogue (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N),
      N₀ ≤ N → F.Setup L.I.a P Bs T pad Cf cf N →
      Real.exp (max 1 Cf*scTau N) ≤ 2 → scTau N ≤ 1 →
      ∀ r u : ℝ, scRf N ≤ r → 3*r ≤ N → r/scTau N ≤ u →
      ∃ G : Finset (Set Phase × Set Phase), G.card ≤ N^198 ∧
        (∀ g ∈ G, MeasurableSet g.2 ∧ RepulsiveChaos.markLaw F.E.f L.I.a g.2 ≤
          ENNReal.ofReal (C*logScale N^2*arr_tube_vol N r u)) ∧
        (∀ g ∈ G, ∀ Zh ξ (i : Fin N), ‖ξ i‖ ≤ 1 → shift Zh ξ i ∈ g.1 → Zh i ∈ g.2) ∧
        ∀ W : arr_Window, W.Valid F N → ∃ g ∈ G, ∀ z,
          (∀ η : Pos, ‖η‖ ≤ 1 → arr_Window.Bounded N (z.1+scRf N • η,z.2)) →
          ∀ v, (v ≤ u ∨ 1 ≤ u) → W.Hit F.E L.I.a r v z → z ∈ g.1 := by
  obtain ⟨A,hA,N₀,H⟩ := arr_tube_catalogue P Bs T pad Cf cf
  refine ⟨2187*A,by positivity,N₀,?_⟩
  intro F N L hn h hexp hτ₁ r u hr hrN ru
  have hn0 : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N from lt_of_lt_of_le (by decide) h.two)
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hn0 _
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn0 _
  have hr0 : 0 ≤ r := hR.le.trans hr
  have hu : scRf N ≤ u :=
    ((le_div_iff₀ hτ).mpr ((mul_le_of_le_one_right hR.le hτ₁).trans hr)).trans ru
  have hru : 3*r/scTau N ≤ 3*u := by rw [mul_div_assoc]; gcongr
  obtain ⟨G,hG,hG',haveG⟩ := H F N L.I.a hn h (3*r) (3*u)
    (hr.trans (by linarith)) hrN hru
  let K := G.image (fun U => (hatTubeErosion N U,U))
  refine ⟨K,Finset.card_image_le.trans hG,?_ ,?_ ,?_⟩
  · intro g hg
    obtain ⟨U,hU,rfl⟩ := Finset.mem_image.mp hg
    refine ⟨(hG' U hU).1,(hG' U hU).2.trans (ENNReal.ofReal_le_ofReal ?_)⟩
    exact (mul_le_mul_of_nonneg_left (hat_tests_tube_vol_three r u hτ hr0 ru) (by positivity)).trans_eq
      (by ring)
  · intro g hg Zh ξ i hi hm
    obtain ⟨U,hU,rfl⟩ := Finset.mem_image.mp hg
    exact hat_tube_of_erosion U Zh ξ i hi hm
  · intro W hW
    obtain ⟨U,hU,hh⟩ := haveG W hW
    refine ⟨(hatTubeErosion N U,U),Finset.mem_image.mpr ⟨U,hU,rfl⟩,?_⟩
    intro z hz v hv hh'
    intro η hη
    let Zh : Config N := fun _ => (z.1+scRf N • η,z.2)
    let ξ : Fin N → Pos := fun _ => η
    let i : Fin N := ⟨0,lt_of_lt_of_le (by decide : 0 < 2) h.two⟩
    have hzi : shift Zh ξ i = z := by
      unfold shift Zh ξ
      simp
    have hh'' : Hits F L false (shift Zh ξ) W.w r v W.l W.r i := by
      simpa [Hits,Step.from',Pred.path,hzi,arr_Window.Hit] using hh'
    have HH := hat_tests_hits_coarsen L P Bs T pad Cf cf h hexp hR.le Zh ξ (fun _ => hη)
      W.w r v W.l W.r hW.1 hW.2.2.1 i hh''
    obtain ⟨t,ht,hd,hv'⟩ := HH
    have hvr : v+2*scRf N ≤ 3*u ∨ 1 ≤ 3*u := by
      rcases hv with hh | hh
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    exact hh (Zh i) (hz η hη) (v+2*scRf N) hvr
      ⟨t,ht,hd.trans (by linarith),hv'⟩

end ChaosF.Proofs
