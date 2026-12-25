module

public import ChaosF.Section7.Proofs.ArrDirectProb
public import ChaosF.Section7.Proofs.StgBdyD

/-! # Boundary layer with future radius at most the past radius -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical
open scoped ENNReal

private theorem arr_mid_cost {N : ℕ} {y z R u t M C A K σ : ℝ}
    (hz : 0 < z) (hR : 0 < R) (hu : 0 < u) (hy : z ≤ y) (ht : 0 < t)
    (hM : 0 ≤ M) (hC : 0 < C) (hA : 0 < A) (hσ : σ ≤ K*y/u) :
    C*(1+σ*u/z)*(z/R)^3*(M/t*(A*(N:ℝ)^2*R^3*u^3)) ≤
      C*A*(1+K)*arr_DMass N ((z,u),y,t) M := by
  have he : 1+σ*u/z ≤ (1+K)*y/z := by
    have h₀ := (le_div_iff₀ hu).mp hσ
    rw [show 1+σ*u/z = (z+σ*u)/z by field_simp,div_le_div_iff_of_pos_right hz]
    linarith only [h₀,hy]
  calc
    _ ≤ C*((1+K)*y/z)*(z/R)^3*(M/t*(A*(N:ℝ)^2*R^3*u^3)) := by gcongr
    _ = _ := by
      simp only [arr_DMass]
      field_simp
      <;> ring

theorem arr_direct_middle (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ : ℝ)
    (hκ : 0 < κ) (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ n₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N) (b : Bool),
      n₀ ≤ N → F.Setup (L.I.from' b) P Bs T pad Cf cf N → (∃ A, L.Ok F A) →
      ∀ (X : (Fin (n+2) → Phase) → ℝ) (M : ℝ),
      arr_DFactor N (RepulsiveChaos.markLaw F.E.f (L.I.from' b)) X M →
      ∀ p, arr_DValid N F p → p.1.1 ≤ p.2.1 → p.2.1 ≤ scRf N →
      arr_DProb F L b κ X p M C := by
  let K := 11+3*κ
  have hk : 0 < K := by dsimp [K]; positivity
  obtain ⟨C,hC,n₁,hprobe⟩ := stg_probe_fixed P hP Bs T pad Cf cf κ hκ n
  obtain ⟨A,hA,n₂,hfix⟩ := stg_fix_mass_K P hP Bs T pad Cf cf (4*K) (by positivity)
  obtain ⟨n₃,hsc⟩ := stg_scale_facts Cf
  obtain ⟨n₄,hwin⟩ := arr_probe_window P Bs T pad Cf cf
  refine ⟨C*A*(1+K),by positivity,n₁+n₂+n₃+n₄+2,?_⟩
  intro F N L b hn h ho X M hx p hp hz hy
  obtain ⟨B,hL⟩ := ho
  obtain ⟨hz₀,hu₀,hy₀,ht⟩ := arr_dvalid_pos h.two hp
  let σ := min (K*p.2.1/p.1.2) (L.T'-L.I.b)
  have hs : 0 ≤ σ := le_min (by positivity) (sub_nonneg.mpr hL.suffix)
  have hs' : L.I.b + σ ≤ L.T' := by linarith only [show σ ≤ L.T'-L.I.b from min_le_right _ _]
  have hs₁ : σ ≤ K*p.2.1/p.1.2 := min_le_left _ _
  have hs₂ : 4*σ*p.1.2 ≤ 4*K*scRf N := by
    linarith only [(le_div_iff₀ hu₀).mp hs₁,mul_le_mul_of_nonneg_left hy hk.le]
  let s := L.I.from' b
  have hI : L.I.b ∈ Icc F.α F.θ := ⟨hL.start.trans hL.order,hL.suffix.trans hL.stop⟩
  have ha : L.I.a ∈ Icc F.α F.θ := ⟨hL.start,hL.order.trans hI.2⟩
  let V := stg_fix_coarse N F s L.I.b σ p.1.2 (n:=0) (fun _ => True)
  have hv : MeasurableSet V := stg_fix_coarse_meas s P Bs T pad Cf cf h
    (hwin F N s (by omega) h).1 L.I.b σ p.1.2 hI (fun _ => True) (by simp)
  have hm := hfix F N s L.I.b σ p.1.2 (by omega) h hI.1 hI.2 hs hp.2.1 hs₂
  let Q (w : Fin (n+2) → Phase) := p.2.2 ≤ X w
  have hR := hy₀.trans_le hy
  have hM := hx.1
  refine arr_dprob_of_le (by positivity)
    (arr_mid_cost hz₀ hR hu₀ hz ht hM hC hA hs₁) ?_
  intro k
  have he := hprobe F N L b (by omega) h ha hL.order hL.suffix hL.stop
    σ p.1.2 hs hs' hp.2.1 Q Q (hx.2 _ ht).1
    (fun w ξ _ => (hx.2 _ ht).2.1 w ξ) _ (by positivity :
      0 ≤ M/p.2.2*(A*(N:ℝ)^2*scRf N^3*p.1.2^3)) (by
      refine le_trans ?_ (arr_factor_bound hx ht hv hm)
      exact mul_le_mul_of_nonneg_left (measure_mono fun w hw =>
        ⟨⟨trivial,hw.2⟩,hw.1⟩) bot_le) _ hp.1 k
  refine (measure_mono ?_).trans he
  rintro Z ⟨f,hf,hfine⟩
  refine ⟨f,hf,?_⟩
  intro i
  obtain ⟨⟨hne,hv₀,t,ht',hhit⟩,hspeed,hpr,hx'⟩ := hfine i
  refine ⟨⟨hne,hv₀,t,⟨ht'.1,?_⟩,hhit⟩,hspeed.2,hx'⟩
  obtain ⟨hc,hr,hrh⟩ := hsc N L.I.h (by omega) (stg_h_le L B hL (by omega))
  have hmem : s ∈ Icc L.I.a L.I.b := by cases b <;> simp [s,Step.from',hL.order]
  obtain ⟨t₁,ht₁,hd⟩ := stg_bdy_time L b Z P Bs T pad Cf cf κ p.2.1 p.1.1 p.1.2 h
    hκ.le hz₀.le hy₀ hp.2.2.1 ha hL.order hmem.1 hmem.2 hL.suffix hL.stop hL.len
    hc hr hrh hp.2.1 _ _ hspeed.1 hspeed.2 hpr t ht' hhit
  suffices hts : t-L.I.b ≤ σ by linarith only [hts]
  refine le_min ((show t-L.I.b ≤ t-t₁ by linarith only [ht₁.2]).trans (hd.trans ?_))
    (by linarith only [ht'.2])
  apply div_le_div_of_nonneg_right _ hu₀.le
  dsimp [K]
  linarith only [mul_le_mul_of_nonneg_left hz hκ.le]

end ChaosF.Proofs
