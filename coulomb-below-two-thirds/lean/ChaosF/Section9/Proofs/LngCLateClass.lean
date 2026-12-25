module

public import ChaosF.Section9.Proofs.LngCLateExcept
public import ChaosF.Section9.Proofs.LngCLateFast
public import ChaosF.Section9.Proofs.LngCLateSlow
public import ChaosF.Section9.Proofs.LngALateCentres
public import ChaosF.Section9.Proofs.LngCPartners

/-! # Classification of ordinary sources after their first attainment -/

@[expose] public section
namespace ChaosF.Proofs
open S3 (Block Entries VisitTest sc live)
open S9 Set Classical

structure lngC_LateClass {N : ℕ} (P : Pm) (D : Block N) (H : Entries N) (t ξ : ℝ)
    (W : Finset (Fin N)) (J : Finset VisitTest) (Q : Finset Phase) : Prop where
  card : (W.card:ℝ) ≤ ξ*D.k
  count : (J.card:ℝ) ≤ sc (-(3*P.κ)) N * D.k
  mean : ∀ τ ∈ J, LOk P D τ ∧ τ.mean ≤ sc (75/1000-1) N
  centres : (Q.card:ℝ) ≤ 2*D.k
  box : ∀ c ∈ Q, ‖c‖ ≤ (N:ℝ)^P.m
  cases : ∀ l, lngC_LateReached D H t l → lngC_LateWitness P D l ∨ l ∈ W ∨
    lngC_LateHit P D J l ∨ ∃ c ∈ Q, ‖Sparse.mark (sc xT N) 0 0 (D.γ 0 l) - c‖ ≤ P.Lv N * sc xVd N

theorem lngC_late_class (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (r : RunConst) (hr : r.Pos) :
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∃ Z₀ : Finset ℝ, (∀ x ∈ Z₀, 0 < x) ∧
    ∀ P : Pm, P.Big m₁ κ₀ Z₀ → ∀ Cs θ : ℝ, 0 < Cs → 0 < θ →
    ∃ N₀ : ℕ, ∀ E : Env, E.ζ = ζ → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ (R : Run N) (Z : ℝ → Config N) (te : ℝ) (g : ℕ) (D : Block N),
      Over pad Cf cf r E R Z te g D → Ready P D T pad Cf cf E.f →
      ∀ H : Entries N, IsHistory D H → ∀ n t, Prefix D H Cs n t →
      ∃ W J Q, lngC_LateClass P D H t θ W J Q := by
  obtain ⟨ma,ka,hka,hA⟩ := lngA_late_meet ζ hζ T pad Cf cf
  obtain ⟨mb,kb,hkb,hB⟩ := lngA_late_centres ζ hζ T pad Cf cf r hr
  obtain ⟨mf,kf,hkf,hF⟩ := lngC_late_fast ζ hζ T pad Cf cf r hr
  obtain ⟨mp,kp,hkp,Z₀,hZ₀,hP⟩ := lngC_partners ζ hζ T pad Cf cf
  refine ⟨2+ma+mb+mf+mp,min (1/1000000000) (min ka (min kb (min kf kp))),
    lt_min (by norm_num) (lt_min hka (lt_min hkb (lt_min hkf hkp))),Z₀,hZ₀,?_⟩
  intro P hp Cs θ hCs hθ
  have hm := hp.m
  have hk := hp.κ.2
  simp only [le_min_iff] at hk
  obtain ⟨hk₀,hk₁,hk₂,hk₃,hk₄⟩ := hk
  have big {m : ℕ} {k : ℝ} (h : m≤P.m) (h' : P.κ≤k) : P.Big m k ∅ :=
    ⟨h,⟨hp.κ.1,h'⟩,⟨Finset.empty_subset _,hp.𝒵.2⟩,hp.pos⟩
  obtain ⟨ξ,hξ,Nc,hNc⟩ := lngC_late_except P ⟨hp.κ.1,hk₀⟩ (by omega) hp.pos.1 θ hθ
  obtain ⟨Na,hNa⟩ := hA P (big (by omega) hk₁)
  obtain ⟨Nb,hNb⟩ := hB P (big (by omega) hk₂) Cs hCs
  obtain ⟨Nf,hNf⟩ := hF P (big (by omega) hk₃) Cs hCs
  obtain ⟨c,hc,h⟩ := hP P ⟨by omega,⟨hp.κ.1,hk₄⟩,hp.𝒵,hp.pos⟩
  obtain ⟨Np,hNp⟩ := h ξ hξ
  obtain ⟨Ns,hNs⟩ := lp_absorb 4 c hc
  refine ⟨Nc+Na+Nb+Nf+Np+Ns,?_⟩
  intro E hζE hT N hn hN R Z te g D hov hd H hh n t ht
  have hζD : D.ζ = ζ := by rw [hov.eq]; exact hζE
  have hslow := lngC_late_slow hd.physical.range.2 (hNa E.f N (by omega) hN D hζD hd H hh)
  obtain ⟨Q,hQ,hbox,hcen⟩ := hNb E hζE hT N (by omega) hN R Z te g D hov hd H hh n t ht
  obtain ⟨J,hJ,hj,hfast⟩ := hNf E hζE hT N (by omega) hN R Z te g D hov hd H hh n t ht
  let B := live D.O fun i => ¬ Sec D i ∧ (N:ℝ)^(-c)*sc xDd N <
    partI D H (fun _ => D.tf+1) (sc xVd N/logScale N) (min D.tf (att D H (sc xDd N) i)) i
  have hB' : (B.card:ℝ) ≤ ξ*D.k := by
    refine le_trans ?_ (hNp E.f N (by omega) hN D hζD hd H hh)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro i hi
    obtain ⟨ho,hb⟩ := lngC_part_live.mp hi
    exact lngC_part_live.mpr ⟨ho,Or.inr (Or.inl hb)⟩
  have hBo : Disjoint B D.O := Finset.disjoint_left.mpr fun i hi => (lngC_part_live.mp hi).1
  obtain ⟨W,hW,hw⟩ := hNc N (by omega) hN D hd B hBo hB' J hJ hj
  refine ⟨W,J,Q,hW,hJ,hj,hQ,hbox,?_⟩
  intro l hl
  by_cases hwl : lngC_LateWitness P D l
  · exact Or.inl hwl
  obtain ⟨j,hjr,hjl,hprior⟩ := lngC_late_prior hslow ht.1.2.2.1 hl hwl
  have base := hw H l j hl.1 hjr.1 hjr.2.1 hjl
  by_cases hbj : j ∈ B
  · exact Or.inr (Or.inl (base (Or.inl hbj)))
  by_cases hdef : lngA_LateDeferred D H j
  · exact Or.inr (Or.inr (Or.inr (hcen l j hl hjr hjl hdef)))
  have hf : lngC_LateFast D H t j := by
    refine ⟨hjr,hprior,?_,?_⟩
    · intro u hu k hk hr'
      exact le_of_not_gt fun hlt => hdef ⟨u,hu,k,hk,hr',by linarith [dps_sc_pos hN xVd]⟩
    obtain ⟨ho,hs,v,hv,_,ha⟩ := hjr
    have ht' := (ha.le.trans hv.2).trans ht.1.2.2.1
    have h₁ : (N:ℝ)^(-c) ≤ 1/4 := by
      rw [Real.rpow_neg (Nat.cast_nonneg _), one_div]
      simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<4) (hNs N (by omega))
    apply le_trans _ (show (N:ℝ)^(-c)*sc xDd N ≤ sc xDd N/4 by
      linarith only [mul_le_mul_of_nonneg_right h₁ (dps_sc_pos hN xDd).le])
    refine le_of_not_gt fun hgt => hbj (lngC_part_live.mpr ⟨ho,hs,?_⟩)
    rw [min_eq_right ht']
    exact hgt
  have hjhit := hfast j hf
  rcases eq_or_ne j l with heq|hne
  · subst j
    exact Or.inr (Or.inr (Or.inl hjhit))
  exact Or.inr (Or.inl (base (Or.inr ⟨hne,hjhit⟩)))

end ChaosF.Proofs
