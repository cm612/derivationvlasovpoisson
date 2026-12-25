module

public import ChaosF.Section9.Proofs.LngCTargetRegularCases
public import ChaosF.Section9.Proofs.LngCTargetBlock
public import ChaosF.Section9.Proofs.LngCTargetCentres
public import ChaosF.Section9.Proofs.LngBInhFree

/-! # Final assembly of the target estimate from the block estimates -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries VisitTest sc eH live)
open S9 Set Classical

/-- Sampling and pooling speeds use part of the enlargement budget. -/
def lngC_TargetTubes (ζ : ℝ → ℝ) (T pad Cf cf : ℝ) (r : RunConst) : Prop :=
  ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ P : Pm, P.Big m₁ κ₀ ∅ → ∀ Cs : ℝ, 0 < Cs →
    ∃ N₀ : ℕ, ∀ E : Env, E.ζ = ζ → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ (R : Run N) (Z : ℝ → Config N) (te : ℝ) (g : ℕ) (D : Block N),
      Over pad Cf cf r E R Z te g D → Ready P D T pad Cf cf E.f →
      ∀ H : Entries N, IsHistory D H → ∀ n t, Prefix D H Cs n t →
        ∃ Q : Pm, Q.Lv N = sc (P.κ/1000) N ∧ lngC_GridTubes D H t Q m₁

private lemma lngC_target_big {P : Pm} {m m' : ℕ} {κ κ' : ℝ} {Z Z' : Finset ℝ}
    (h : P.Big m κ Z) (hm : m' ≤ m) (hk : κ ≤ κ') (hz : Z' ⊆ Z) : P.Big m' κ' Z' :=
  ⟨hm.trans h.m, ⟨h.κ.1,h.κ.2.trans hk⟩, ⟨hz.trans h.𝒵.1,h.𝒵.2⟩, h.pos⟩

theorem lngC_target_assembly (hB : Work.ScoreBumpsUnif)
    (hlong_partners : ∀ (ζ : ℝ → ℝ) (_hζ : Cutoff ζ) (T pad Cf cf : ℝ),
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∃ 𝒵₀ : Finset ℝ, (∀ x ∈ 𝒵₀, 0 < x) ∧ ∀ P : Pm, P.Big m₁ κ₀ 𝒵₀ → ∃ c : ℝ, 0 < c ∧ ∀ θ : ℝ, 0 < θ → ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N →
      ∀ D : Block N, D.ζ = ζ → Ready P D T pad Cf cf f → ∀ H : Entries N, IsHistory D H →
        ((live D.O fun i => (¬ Sec D i ∧ ∃ x, IsLvl N x ∧ (N : ℝ) ^ (-c) * sc x N < partI D H (stopD D H) (sc (xVp x) N / logScale N) (min D.tf (att D H (sc x N) i)) i) ∨
          (¬ Sec D i ∧ (N : ℝ) ^ (-c) * sc xDd N < partI D H (fun _ => D.tf + 1) (sc xVd N / logScale N) (min D.tf (att D H (sc xDd N) i)) i) ∨
          (N : ℝ) ^ (-c) * sc eH N < crossP D H D.tf i).card : ℝ) ≤ θ * D.k)
    (hlate_sources : ∀ (ζ : ℝ → ℝ) (_hζ : Cutoff ζ) (T pad Cf cf : ℝ) (r : RunConst) (_hr : r.Pos),
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∃ 𝒵₀ : Finset ℝ, (∀ x ∈ 𝒵₀, 0 < x) ∧ ∀ P : Pm, P.Big m₁ κ₀ 𝒵₀ → ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ Cs θ : ℝ, 0 < Cs → 0 < θ → ∃ N₀ : ℕ, ∀ E : Env, E.ζ = ζ → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ (R : Run N) (Z : ℝ → Config N) (te : ℝ) (g : ℕ) (D : Block N), Over pad Cf cf r E R Z te g D → Ready P D T pad Cf cf E.f →
        ∀ H : Entries N, IsHistory D H → ∀ n t, Prefix D H Cs n t → ∀ D' ∈ Icc (sc (eH - δ) N) (sc xD N), ∀ Lst : ℝ → Finset VisitTest, (∀ x, IsLvl N x → FinalList P D D' x (Lst x)) →
          ((live D.O fun i => ¬ Sec D i ∧ ∃ x, IsLvl N x ∧ x < xD ∧ att D H (sc x N) i ≤ min t (entry D H i) ∧
              (∃ τ ∈ Lst x, ∃ u, att D H (sc x N) i + sc (xT + x - xD) N ≤ u ∧ Hits P D τ u i) ∧
              (N : ℝ) ^ (-c) * sc x N < partI D H (fun _ => D.tf + 1) (sc (xVp x) N / logScale N) (att D H (sc x N) i) i -
                partI D H (stopD D H) (sc (xVp x) N / logScale N) (att D H (sc x N) i) i).card : ℝ) ≤ θ * (D.k * (sc xD N / D')))
    (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (r : RunConst) (hr : r.Pos)
    (htub : lngC_TargetTubes ζ T pad Cf cf r) :
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∃ 𝒵₀ : Finset ℝ, (∀ x ∈ 𝒵₀, 0 < x) ∧ ∀ P : Pm, P.Big m₁ κ₀ 𝒵₀ → ∃ δ : ℝ, 0 < δ ∧ ∀ Cs θ : ℝ, 0 < Cs → 0 < θ → ∃ N₀ : ℕ, ∀ E : Env, E.ζ = ζ → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ (R : Run N) (Z : ℝ → Config N) (te : ℝ) (g : ℕ) (D : Block N), Over pad Cf cf r E R Z te g D → Ready P D T pad Cf cf E.f →
        ∀ H : Entries N, IsHistory D H → ∀ n t, Prefix D H Cs n t → ∀ D' ∈ Icc (sc (eH - δ) N) (sc xD N),
          ∃ (Ex : Finset (Fin N)) (Aux : Finset Pos) (Lst : ℝ → Finset VisitTest), (Ex.card : ℝ) ≤ θ * (D.k * (sc xD N / D')) ∧ (Aux.card : ℝ) ≤ θ * D.k ∧ (∀ v ∈ Aux, ‖v‖ ≤ (N : ℝ) ^ m₁) ∧
            (∀ x, IsLvl N x → FinalList P D D' x (Lst x)) ∧
            ∀ i, i ∉ D.O → i ∉ Ex → D' ≤ imp D H t i → ¬ Sec D i ∧ ∃ x, IsLvl N x ∧ x < xD ∧ ∃ τ ∈ Lst x, ∃ u₂, Hits P D τ u₂ i ∧ ∃ u₁ ∈ Icc 0 D.tf, u₁ < trg D H D' i ∧ u₁ + sc (xT + x - xD) N ≤ u₂ ∧
              (((∃ v ∈ Aux, ‖(D.γ 0 i).2 - v‖ ≤ P.Lv N * sc (xVs x) N) ∨ ∃ l, l ∈ cur D H u₁ ∧ ‖(D.γ 0 i).2 - (D.γ 0 l).2‖ ≤ P.Lv N * sc (xVs x) N) ∨
                ∃ l, l ∉ cur D H u₁ ∧ l ≠ i ∧ ‖(D.bar u₁ i).2 - (D.bar u₁ l).2‖ ≤ P.Lv N * sc (xVp x) N ∧
                  ‖(D.bar u₁ i).1 - (D.bar u₁ l).1‖ ≤ P.Lv N * (if Sec D l then sc (xT + xf) N else sc (xT + xD) N)) := by
  obtain ⟨mt,kt,hkt,ht⟩ := htub
  obtain ⟨mr,kr,hkr,Z₀,hZ₀,hrg⟩ := lngC_target_regular_cases hlong_partners hlate_sources ζ hζ T pad Cf cf r hr
  obtain ⟨mc,kc,hkc,hc⟩ := lngC_target_centres hB ζ hζ T pad Cf cf r hr
  obtain ⟨mf,kf,hkf,hf⟩ := lngB_inh_free ζ hζ T pad Cf cf
  obtain ⟨ma,ka,hka,ha⟩ := lngB_regular (lngB_strong sv_projected_virial) ζ hζ T pad Cf cf
  let M := 7+mt+mr+mc+mf+ma
  let k := min (1/1000000000 : ℝ) (min kt (min kr (min kc (min kf ka))))
  have hk : 0 < k := lt_min (by norm_num) (lt_min hkt (lt_min hkr (lt_min hkc (lt_min hkf hka))))
  refine ⟨M,k,hk,Z₀,hZ₀,?_⟩
  intro P hp
  have hks : k ≤ 1/1000000000 ∧ k ≤ kt ∧ k ≤ kr ∧ k ≤ kc ∧ k ≤ kf ∧ k ≤ ka := by
    simpa only [le_min_iff] using (show k ≤ min (1/1000000000 : ℝ)
      (min kt (min kr (min kc (min kf ka)))) from le_rfl)
  obtain ⟨hk0,hkt',hkr',hkc',hkf',hka'⟩ := hks
  have hm : 7 ≤ M := by unfold M; omega
  have hmt : mt ≤ M := by unfold M; omega
  obtain ⟨δ,hδ,hδ',hrg'⟩ := hrg P (lngC_target_big hp (by unfold M; omega) hkr' (Finset.Subset.refl _))
  obtain ⟨C,hC,Na,hNa⟩ := ha P (lngC_target_big hp (by unfold M; omega) hka' (Finset.empty_subset _))
  obtain ⟨Nf,hNf⟩ := hf P (lngC_target_big hp (by unfold M; omega) hkf' (Finset.empty_subset _))
  refine ⟨δ,hδ,?_⟩
  intro Cs θ hCs hθ
  have hθ' : 0 < θ/5 := by positivity
  obtain ⟨Nr,hNr⟩ := hrg' Cs (θ/5) hCs hθ'
  obtain ⟨Nt,hNt⟩ := ht P (lngC_target_big hp hmt hkt' (Finset.empty_subset _)) Cs hCs
  obtain ⟨c,hc',Nc,hNc⟩ := hc P (lngC_target_big hp (by unfold M; omega) hkc' (Finset.empty_subset _)) Cs hCs
  obtain ⟨Nv,hNv⟩ := lp_absorb (1/θ) c hc'
  obtain ⟨Np,hNp⟩ := lp_absorb (3/pad) (-xT) (by norm_num [xT,eta])
  obtain ⟨Nb,hNb⟩ := lngB_inh_box
  obtain ⟨Nl,hNl⟩ := lngC_target_block P ⟨hp.κ.1,hp.κ.2.trans hk0⟩ (hm.trans hp.m) hp.pos.1 (θ/5) C hθ' hC
  refine ⟨Na+Nf+Nr+Nt+Nc+Nv+Np+Nb+Nl,?_⟩
  intro E hζE hT N hn hN R Z te g D hov hD H hh n t hpre D' hd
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
  have hfree := hNf E.f N (by omega) hN D hζD hD H hh
  obtain ⟨Q,hQ,htubes⟩ := hNt E hζE hT N (by omega) hN R Z te g D hov hD H hh n t hpre
  have hex := hNr E hζE hT N (by omega) hN R Z te g D hov hD H hh n t hpre D' hd
  obtain ⟨Aux,haux,hpoly,hcent⟩ := hNc E hζE hT N (by omega) hN R Z te g D hov hD H hh n t hpre
    (hNb N (by omega) hN D P hD)
  have hd' : D' ∈ Icc (sc (eH - 1/1000) N) (sc xD N) :=
    ⟨(Real.rpow_le_rpow_of_exponent_le hN₁ (by linarith : eH-1/1000 ≤ eH-δ)).trans hd.1,hd.2⟩
  obtain ⟨Ex,F,hE,hF,hw⟩ := hNl N (by omega) hN D H hD hpad hh t ⟨hpre.1.2.1,hpre.1.2.2.1⟩
    D' hd' Q hQ mt (hmt.trans hp.m) htubes hreg hex Aux hcent hfree
  refine ⟨Ex,Aux,F,by rwa [show 5*(θ/5) = θ by ring] at hE,?_,?_,hF,hw⟩
  · have hsmall : (N : ℝ) ^ (-c) ≤ θ := by
      rw [Real.rpow_neg hN₀.le, ← one_div, div_le_iff₀ (Real.rpow_pos_of_pos hN₀ _)]
      linarith [(div_le_iff₀ hθ).mp (hNv N (by omega))]
    exact haux.trans (mul_le_mul_of_nonneg_right hsmall ((Real.rpow_nonneg hN₀.le _).trans hD.k_low))
  intro v hv
  have h4 : (4 : ℝ) ≤ M := by exact_mod_cast (show 4 ≤ M by omega)
  rw [← Real.rpow_natCast]
  exact (hpoly v hv).trans (Real.rpow_le_rpow_of_exponent_le hN₁ h4)

end ChaosF.Proofs
