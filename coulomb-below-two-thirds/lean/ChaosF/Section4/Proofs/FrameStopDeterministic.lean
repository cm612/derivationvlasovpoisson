module
public import ChaosF.Section4.Proofs.BaseLik
public import ChaosF.Section4.Proofs.FrameStopPath

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical
open scoped Interval

/-- The last mesh gap, of size N^{-10}, pays the crude N^4 near-score cap. -/
theorem frame_stop_mesh_cap {Cf : ℝ} {N : ℕ} (hN : 2≤N) (hCfN : 64*Cf≤(N:ℝ)) :
    64*Cf*(N:ℝ)^4*(N:ℝ)^(-10:ℝ)≤likelihoodScale N := by
  have hn : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hn0 : 0<(N:ℝ) := by linarith
  have hp : 1≤likelihoodScale N := Real.one_le_rpow hn (by norm_num [eta])
  have he : (N:ℝ)^(-10:ℝ)=((N:ℝ)^10)⁻¹ := by rw [Real.rpow_neg hn0.le,show (10:ℝ)=((10:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  rw [he,←div_eq_mul_inv]
  apply (div_le_iff₀ (by positivity)).mpr
  calc _ ≤ (N:ℝ)^5 := by nlinarith only [mul_le_mul_of_nonneg_right hCfN (show 0≤(N:ℝ)^4 by positivity)]
    _ ≤ (N:ℝ)^10 := pow_le_pow_right₀ hn (by omega)
    _ ≤ _ := le_mul_of_one_le_left (by positivity) hp

/-- On an initial configuration passing both the mesh-prefix tests and
the outer path tests, Gronwall keeps the likelihood strictly below the
stop. The choice B is made only from the leading outer constant, not
from the confidence or mesh onset. -/
theorem frame_stop_deterministic {E : Env} {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (hcd : ChaosData E.T pad Cf cf E.f)
    {χ : ℝ→ℝ} (hχ : RadialCutoff χ) (N : ℕ) (hN : 2≤N) (hCfN : 64*Cf≤(N:ℝ))
    {C R cn co : ℝ} (hC : 0<C) (hR : 0≤R) (hcn : 0<cn) (hco : 0<co)
    (Z : Config N)
    (hRate : ∀ t∈Icc 0 E.T,∀ W : Config N,
      |General.likelihoodRate (E.K N) E.f t W-scoreSum E.f (E.K N) t W|≤R) :
    let p := likelihoodScale N
    let A := 3+R*E.T
    let B := (A+1)*Real.exp (C*E.T)+1
    let σ := General.stopTime (E.K N) E.f E.T (B*p) Z
    let L := fun t=>General.likelihood (E.K N) E.f t Z
    let Qn := fun t=>scoreSum E.f (nearK E χ N) t (General.flow (E.K N) t Z)
    let Qo := fun t=>scoreSum E.f (fun x=>E.K N x-nearK E χ N x) t (General.flow (E.K N) t Z)
    (∀ s∈obsMesh E.T N,s≤σ→|∫ u in (0:ℝ)..s,Qn u|≤(N:ℝ)^(-cn)*p) →
    (∀ t∈Icc 0 σ,|∫ u in (0:ℝ)..t,Qo u|≤(N:ℝ)^(-co)*p+C*(∫ u in (0:ℝ)..t,p+max 0 (L u))) →
    ∀ t∈Icc 0 E.T, |L t|≤B*p := by
  intro p A B σ L Qn Qo hn ho
  have hT := hE.data.T_pos
  have hn1 : 1≤N := by omega
  have hn0 : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hnR : 1≤(N:ℝ) := by exact_mod_cast hn1
  have hp : 1≤p := Real.one_le_rpow hnR (by norm_num [eta])
  have hp0 : 0<p := by linarith
  have hA : 0≤A := by dsimp [A]; positivity
  have hB : 0<B := by dsimp [B]; positivity
  have hε : 0<E.ε N := Real.rpow_pos_of_pos hn0 _
  have hK := tested_core_flowKernel E.ζ hE.cut hε
  have hstop := bl_stop_facts hK (mul_pos hB hp0) hE.data hn1
  have hσ : σ∈Icc 0 E.T := hstop.2.1 Z
  by_cases hZ : Z∈General.goodInitial (E.K N)
  swap
  · intro t ht
    simp [L,General.likelihood,hZ]
    positivity
  obtain ⟨hQnc,hQnb⟩ := frame_stop_near_path hE hcd hχ N hN Z
  have hnCap := frame_stop_mesh_integral hσ hN Qn hQnc
    (show 0≤64*Cf*(N:ℝ)^4 by have := hE.data.C_pos; positivity) hQnb hn
  have hsmall := frame_stop_mesh_cap hN hCfN
  have hpow (c : ℝ) (hc : 0<c) : (N:ℝ)^(-c)*p≤p := by
    apply mul_le_of_le_one_left hp0.le
    exact Real.rpow_le_one_of_one_le_of_nonpos hnR (by linarith)
  have hdecomp := frame_stop_path_decomp hE hcd hχ N hN hZ hR hRate
  have hLbound (t : ℝ) (ht : t∈Icc 0 σ) : |L t|≤A*p+C*(∫ u in (0:ℝ)..t,p+max 0 (L u)) := by
    have htT : t∈Icc 0 E.T := ⟨ht.1,ht.2.trans hσ.2⟩
    have h1 := hnCap t ht
    have h2 := ho t ht
    have h3 := hdecomp t htT
    change |L t|≤|∫ u in (0:ℝ)..t,Qn u|+|∫ u in (0:ℝ)..t,Qo u|+R*t at h3
    have h4 := mul_le_mul_of_nonneg_left htT.2 hR
    have h5 : R*E.T≤(R*E.T)*p := le_mul_of_one_le_right (by positivity) hp
    dsimp [A]
    linarith only [h1,h2,h3,h4,h5,hsmall,hpow cn hcn,hpow co hco]
  have hLc : ContinuousOn L (Icc 0 E.T) := bl_lk_cont hK hE.data hn1 Z
  have hg := frame_stop_gronwall hσ hp0 hA hC L hLc hLbound
  have hσT : σ=E.T := by
    by_contra! hne
    have hσlt : σ<E.T := lt_of_le_of_ne hσ.2 hne
    have hhit : L σ=B*p := hstop.2.2.2 Z hσlt
    have hbound := hg σ ⟨hσ.1,le_rfl⟩
    rw [hhit,abs_of_nonneg (mul_nonneg hB.le hp0.le)] at hbound
    dsimp [B] at hbound
    nlinarith only [hbound,hp0]
  intro t ht
  have hb := hg t (by rw [hσT]; exact ht)
  exact hb.trans (by dsimp [B]; nlinarith only [hp0])

end ChaosF.Proofs
