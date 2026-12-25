module

public import ChaosF.Section9.Proofs.LngCLateCount
public import ChaosF.Section9.Proofs.LngALateImpulse
public import ChaosF.Section9.Proofs.LngALateBins

/-! # Late regular sources before the separated visit (L10705–10927) -/

@[expose] public section
namespace ChaosF.Proofs
open S3 (Block Entries VisitTest sc live eH)
open S9 Set Classical

theorem lngC_late_sources (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (r : RunConst) (hr : r.Pos) :
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∃ 𝒵₀ : Finset ℝ, (∀ x ∈ 𝒵₀, 0 < x) ∧ ∀ P : Pm, P.Big m₁ κ₀ 𝒵₀ → ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ Cs θ : ℝ, 0 < Cs → 0 < θ → ∃ N₀ : ℕ, ∀ E : Env, E.ζ = ζ → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ (R : Run N) (Z : ℝ → Config N) (te : ℝ) (g : ℕ) (D : Block N), Over pad Cf cf r E R Z te g D → Ready P D T pad Cf cf E.f →
        ∀ H : Entries N, IsHistory D H → ∀ n t, Prefix D H Cs n t → ∀ D' ∈ Icc (sc (eH - δ) N) (sc xD N), ∀ Lst : ℝ → Finset VisitTest, (∀ x, IsLvl N x → FinalList P D D' x (Lst x)) →
          ((live D.O fun i => ¬ Sec D i ∧ ∃ x, IsLvl N x ∧ x < xD ∧ att D H (sc x N) i ≤ min t (entry D H i) ∧
              (∃ τ ∈ Lst x, ∃ u, att D H (sc x N) i + sc (xT + x - xD) N ≤ u ∧ Hits P D τ u i) ∧
              (N : ℝ) ^ (-c) * sc x N < partI D H (fun _ => D.tf + 1) (sc (xVp x) N / logScale N) (att D H (sc x N) i) i -
                partI D H (stopD D H) (sc (xVp x) N / logScale N) (att D H (sc x N) i) i).card : ℝ) ≤ θ * (D.k * (sc xD N / D')) := by
  obtain ⟨ma,ka,hka,hA⟩ := lngA_late_meet ζ hζ T pad Cf cf
  obtain ⟨mr,kr,hkr,hR⟩ := lngC_part_regular ζ hζ T pad Cf cf
  obtain ⟨mc,kc,hkc,Z₀,hZ₀,hC⟩ := lngC_late_class ζ hζ T pad Cf cf r hr
  have hd := lngC_part_δ_pos
  refine ⟨2+ma+mr+mc,min lngC_part_δ (min ka (min kr kc)),lt_min hd (lt_min hka (lt_min hkr hkc)),Z₀,hZ₀,?_⟩
  intro P hp
  refine ⟨lngC_part_δ,1/1000,hd,by norm_num,?_⟩
  intro Cs θ hCs hθ
  have hm := hp.m
  have hk := hp.κ.2
  simp only [le_min_iff] at hk
  obtain ⟨hk₀,hk₁,hk₂,hk₃⟩ := hk
  have big {m : ℕ} {k : ℝ} (h : m≤P.m) (h' : P.κ≤k) : P.Big m k ∅ :=
    ⟨h,⟨hp.κ.1,h'⟩,⟨Finset.empty_subset _,hp.𝒵.2⟩,hp.pos⟩
  have hκ : 0<P.κ ∧ P.κ≤1/1000000000 :=
    ⟨hp.κ.1,hk₀.trans (by norm_num [lngC_part_δ,eta])⟩
  obtain ⟨ξ,hξ,Nb,hNb⟩ := lngA_late_bins P hκ (by omega) hp.pos.1 θ hθ
  obtain ⟨Na,hNa⟩ := hA P (big (by omega) hk₁)
  obtain ⟨Nr,hNr⟩ := hR P (big (by omega) hk₂)
  obtain ⟨Nc,hNc⟩ := hC P ⟨by omega,⟨hp.κ.1,hk₃⟩,hp.𝒵,hp.pos⟩ Cs ξ hCs hξ
  obtain ⟨Ni,hNi⟩ := lngA_late_impulse
  obtain ⟨Ns,hNs⟩ := lp_absorb 2 lngC_part_δ hd
  refine ⟨Nb+Na+Nr+Nc+Ni+Ns,?_⟩
  intro E hζE hT N hn hN R Z te g D hov hrdy H hh n t ht D' hd' L hL
  have hζD : D.ζ = ζ := by rw [hov.eq]; exact hζE
  obtain ⟨W,J,Q,hclass⟩ := hNc E hζE hT N (by omega) hN R Z te g D hov hrdy H hh n t ht
  obtain ⟨X,hX,hgood⟩ := hNb N (by omega) hN D hrdy H t W J Q hclass D' hd' L hL
  have hreg := hNr E.f N (by omega) hN D hζD hrdy H hh
  have hmeet := hNa E.f N (by omega) hN D hζD hrdy H hh
  apply le_trans _ hX
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro i hi
  obtain ⟨ho,hs,y,hy,_,ha,⟨τ,hτ,v,hv,hit⟩,himp⟩ := lngC_part_live.mp hi
  by_contra hiX
  obtain ⟨b,hb,A,hfew,σ,hσ,hv'⟩ := hgood i ho hiX y hy τ hτ v hit
  have hatt : att D H (sc y N) i ∈ Icc 0 D.tf :=
    ⟨lngC_target_att_nonneg H i hrdy.physical.range.1 y,(le_min_iff.mp ha).1.trans ht.1.2.2.1⟩
  obtain ⟨z,hz,_,_,x,hx,hlarge⟩ := hNi N (by omega) hN D hrdy.physical H hh hreg i ho y hy.1
    _ hatt (le_min_iff.mp ha).2 himp
  exact hlarge.not_ge (lngC_late_count hN (hNs N (by omega)) (by omega) hk₀ hrdy.sources hrdy.box
    hmeet ho hs ht.1.2.2.1 hrdy.physical.range.2 ha hb hσ hv hv' hz hx hfew)

end ChaosF.Proofs
