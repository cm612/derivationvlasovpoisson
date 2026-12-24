module
public import ChaosF.Section5.Proofs.FutureBinSelect
public import ChaosF.Section5.Proofs.FutureEndpointSpeed
public import ChaosF.Section5.Proofs.AvgScaleArithmetic

@[expose] public section
namespace ChaosF.Proofs
open Set Filter ChaosF.S3

/-- Uniform room for actual past and future visits, and uniform
endpoint speed control from the square estimate. -/
theorem future_actual_geometry (pad Cf Cl A : ℝ) (hp : 0<pad) (hCl : 0≤Cl) (hA : 1≤A) (ml : ℕ) :
    ∃ N₀ : ℕ,∀ N≥N₀,2≤N → ∀ r : ℝ,0<r → (N:ℝ)*scTau N*r^2≤1 →
      A*r≤scH N ∧ scTau N≤1/4 ∧ 2*scTau N<pad ∧
      max 1 Cf*(2*scH N+2*scTau N)≤1/21 ∧
      Cf*scH N≤1/16 ∧ Cf*scH N^2≤1/16 ∧
      Cl*logScale N^ml*scH N≤1 := by
  obtain ⟨Nr,hNr⟩ := future_enlarged_radius A hA
  let c := max 1 Cf
  have hc : 1≤c := le_max_left _ _
  obtain ⟨Nt,hNt⟩ := visit_tau_small (min (pad/4) (1/(256*c))) (lt_min (by positivity) (by positivity))
  obtain ⟨Nl,hNl⟩ := eventually_atTop.mp (RepulsiveChaos.StepRest.logPow_rpow_small Cl (260880*eta) 1 ml
    (by norm_num [eta]) one_pos)
  refine ⟨max Nr (max Nt Nl),?_⟩
  intro N hN h2 r hr hm
  obtain ⟨hh,hτ,_,_,_,hhτ,hdh,hh1,_,_,_,_,_⟩ := future_step_scales N h2
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hR := hNr N (by omega) h2 r hr hm
  have ht := hNt N (by omega)
  have htc := ht.trans (min_le_right _ _)
  have htp := ht.trans (min_le_left _ _)
  have hct : c*scTau N≤1/256 := by
    have h := (le_div_iff₀ (show 0<256*c by positivity)).mp htc
    nlinarith
  have ht1 : scTau N≤1/256 := (le_mul_of_one_le_left hτ.le hc).trans hct
  have hCh : Cf*scH N≤1/256 := by
    calc
      _ ≤ c*scH N := mul_le_mul_of_nonneg_right (le_max_right _ _) hh.le
      _ ≤ c*scTau N := mul_le_mul_of_nonneg_left hhτ (zero_le_one.trans hc)
      _ ≤ _ := hct
  have hCh2 : Cf*scH N^2≤1/256 := by
    calc
      _ = (Cf*scH N)*scH N := by ring
      _ ≤ (1/256)*scH N := mul_le_mul_of_nonneg_right hCh hh.le
      _ ≤ _ := by linarith
  have hlog := hNl N (by omega)
  refine ⟨hR.trans hdh,by linarith,by linarith,?_,by linarith,by linarith,?_⟩
  · have h := mul_le_mul_of_nonneg_left (show 2*scH N+2*scTau N≤4*scTau N by linarith) (zero_le_one.trans hc)
    unfold c at hct h
    nlinarith only [h,hct]
  · simpa [scH,powScale,logScale,eta] using hlog

/-- With the same square witness on S₀, every pair of retained
reference endpoint marks and their future velocities fits the
single velocity cap V=20L². -/
theorem future_actual_velocity_cap {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf)
    {N : ℕ} (hN : 2≤N) (I : Step N) (hI : I.Inner) (ht : I.InTime E.T)
    (Z : ℝ→Config N) (S₀ : Finset (Fin N)) (Λ : ℝ) (m₁ : ℕ)
    (hS : I.IsList Z Λ m₁ S₀) (hΛ : 0≤Λ) (hΛh : Λ*scH N≤1)
    (hW : ∀ t∈Icc 0 (scTau N),I.b+t∈paddedWindow E.T pad)
    (hsm : max 1 Cf*(2*scH N+2*scTau N)≤1/21)
    (back : Bool) (s : Fin N→ℝ)
    (hs : ∀ i∈S₀,∀ t∈Icc I.a I.b,‖I.dev E Z back t i‖≤s i)
    (hsq : ∑ i∈S₀,s i^2≤Λ*scH N) :
    ∀ i∈S₀,∀ j∈S₀,
    let V := 20*logScale N^2
    let w := I.ref E Z back I.b
    max (scd N/scH N) ‖(w i).2-(w j).2‖≤V ∧
    ∀ t∈Icc 0 (scTau N),‖(ref E.φ I.b t (w i)).2-(ref E.φ I.b t (w j)).2‖≤V := by
  obtain ⟨hh,hτ,hd,_,_,hhτ,hdh,_,_,_,_,_,_⟩ := future_step_scales N hN
  have hlog := mid_logScale_one_le N hN
  have hspeed := future_endpoint_speed I Z S₀ S₀ (Finset.Subset.refl _) Λ m₁ hS ht.order (by positivity) back s hs hsq
  have hroot : Real.sqrt (Λ*scH N)≤1 := by
    exact (Real.sqrt_le_iff).2 ⟨by norm_num,by simpa using hΛh⟩
  have hbW : I.b∈paddedWindow E.T pad := by simpa using hW 0 ⟨le_rfl,hτ.le⟩
  have hCτ : Cf*scTau N≤1 := by
    have hc := zero_le_one.trans (le_max_left (1:ℝ) Cf)
    have hx := mul_le_mul_of_nonneg_left (show scTau N≤2*scH N+2*scTau N by linarith) hc
    have hy := mul_le_mul_of_nonneg_right (le_max_right (1:ℝ) Cf) hτ.le
    linarith
  intro i hi j hj V w
  have hi0 : ‖(w i).2‖≤3*logScale N^2 := by
    have h := hspeed i hi
    change ‖(w i).2‖≤_ at h
    nlinarith only [h,hroot,show 1≤logScale N^2 by nlinarith]
  have hj0 : ‖(w j).2‖≤3*logScale N^2 := by
    have h := hspeed j hj
    change ‖(w j).2‖≤_ at h
    nlinarith only [h,hroot,show 1≤logScale N^2 by nlinarith]
  refine ⟨max_le ?_ ?_,?_⟩
  · exact ((div_le_one hh).2 hdh).trans (by unfold V; nlinarith)
  · have h := norm_sub_le (w i).2 (w j).2
    unfold V; linarith [hi0,hj0,sq_nonneg (logScale N)]
  · intro t ht'
    have hiD := future_endpoint_abs_drift hE hbW hτ.le hW (w i) t ht'
    have hjD := future_endpoint_abs_drift hE hbW hτ.le hW (w j) t ht'
    have hiV := norm_sub_norm_le (ref E.φ I.b t (w i)).2 (w i).2
    have hjV := norm_sub_norm_le (ref E.φ I.b t (w j)).2 (w j).2
    have h := norm_sub_le (ref E.φ I.b t (w i)).2 (ref E.φ I.b t (w j)).2
    unfold V
    nlinarith only [hiD,hjD,hiV,hjV,h,hi0,hj0,hCτ,show 1≤logScale N^2 by nlinarith]
end ChaosF.Proofs
