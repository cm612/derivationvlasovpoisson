module
public import RepulsiveChaos.Restart.Rest.Canonical.Bounds
public import RepulsiveChaos.Restart.Shells
public import RepulsiveChaos.Restart.Rest.Canonical.NearBasic

@[expose] public section
namespace RepulsiveChaos.RestartRest
open CoulombCutoff MeasureTheory Set Filter Classical
open scoped ENNReal

/-- Absolute triangle inequality after the exact partition, using one envelope
for both primitives. -/
theorem primitive_abs_partition (δ σ : ℝ) (χ : ℝ → ℝ) (N : ℕ)
    (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (t : ℝ) (K₀ : Pos → Pos) (m : ℕ)
    (sh : Fin m → RestartShell) (z z' : Phase) (hτ : 0≤avgTau δ N)
    (hP : primitiveP f φ (nearForce χ δ σ N) N (avgTau δ N) t z z' =
      primitiveP f φ K₀ N (avgTau δ N) t z z'+∑ k,∑ late : Bool,shellPrimitive δ N late (sh k) f φ t z z')
    (hB : primitiveB f φ (nearForce χ δ σ N) N (avgTau δ N) t z z' =
      primitiveB f φ K₀ N (avgTau δ N) t z z'+∑ k,∑ late : Bool,shellB δ N late (sh k) f φ t z z') :
    nearPrimitiveAbs δ σ χ N f φ t z z' ≤
      |primitiveP f φ K₀ N (avgTau δ N) t z z'|+avgTau δ N*|primitiveB f φ K₀ N (avgTau δ N) t z z'|+
        ∑ k,∑ late : Bool,(|shellPrimitive δ N late (sh k) f φ t z z'|+
          avgTau δ N*|shellB δ N late (sh k) f φ t z z'|) := by
  unfold nearPrimitiveAbs
  rw [hP,hB]
  have hP' : |primitiveP f φ K₀ N (avgTau δ N) t z z'+∑ k,∑ late : Bool,shellPrimitive δ N late (sh k) f φ t z z'|≤
      |primitiveP f φ K₀ N (avgTau δ N) t z z'|+∑ k,∑ late : Bool,|shellPrimitive δ N late (sh k) f φ t z z'| :=
    (abs_add_le _ _).trans (add_le_add le_rfl
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => Finset.abs_sum_le_sum_abs _ _)))
  have hB' : |primitiveB f φ K₀ N (avgTau δ N) t z z'+∑ k,∑ late : Bool,shellB δ N late (sh k) f φ t z z'|≤
      |primitiveB f φ K₀ N (avgTau δ N) t z z'|+∑ k,∑ late : Bool,|shellB δ N late (sh k) f φ t z z'| :=
    (abs_add_le _ _).trans (add_le_add le_rfl
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => Finset.abs_sum_le_sum_abs _ _)))
  refine (add_le_add hP' (mul_le_mul_of_nonneg_left hB' hτ)).trans_eq ?_
  simp only [mul_add,Finset.mul_sum,Finset.sum_add_distrib]
  ring

set_option maxHeartbeats 1000000 in
/-- CP4 plus a uniform row mean. Aggregate the absolute shells first;
this permits a single application of omission rather than intersecting
a logarithmic number of omitted lists. -/
theorem near_primitive_moments (δ σ T pad Cdata cdata : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0<δ) (hδ' : δ≤1/100) (hσ : 0<σ) (hσ' : σ<δ/2) :
    ∃ C : ℝ, 0<C ∧ ∃ N₀ : ℕ,∀ N≥N₀,2≤N →
      ∀ f, RepulsiveData T pad Cdata cdata f → ∀ φ, TransportsReference T pad f φ →
      ∀ t∈Icc 0 T,
        let U := nearPrimitiveAbs δ σ χ N f φ t
        Measurable (Function.uncurry U) ∧
        (∀ z z', 0≤U z z' ∧ U z z'≤C*logScale N*charge N/coreRadius δ N) ∧
        (∀ z, Integrable (U z) (markLaw f t) ∧
          (N:ℝ)*(∫ z', U z z' ∂markLaw f t)≤C*logScale N*(charge N/coreRadius δ N+avgTau δ N*radiusR δ N)) := by
  by_cases hpad : 0<pad
  swap
  · exact ⟨1,one_pos,0,fun N hn hn2 f hf => (hpad hf.pad_pos).elim⟩
  obtain ⟨Cs,hCs,Ns,hDec⟩ := restart_shell_decompose δ σ χ hχ hδ hδ' hσ hσ'
  obtain ⟨Bp,hBp,Np,hP⟩ := shell_visit_and_primitive_bound δ σ T pad Cdata cdata Cs hδ hδ' hσ hσ' hCs 4 (by norm_num)
  obtain ⟨Bb,hBb,Nb,hB⟩ := shell_B_bound δ σ T pad Cdata cdata Cs hδ hδ' hσ hσ' hCs 4 (by norm_num)
  obtain ⟨Bm,hBm,Nm,hMean⟩ := shell_visit_mean δ σ T pad Cdata cdata Cs hδ hδ' hσ hσ' hCs 4 (by norm_num)
  obtain ⟨Ct,τt,hCt,hτt,hTiny⟩ := tiny_ball_pair_sup T pad Cdata cdata
  obtain ⟨Cb,τb,hCb,hτb,hTinyB⟩ := tiny_ball_B_sup T pad Cdata cdata
  obtain ⟨Nw,hW⟩ := avgTau_window δ T pad (min τt τb) hδ hδ' hpad (lt_min hτt hτb)
  obtain ⟨Nd,hSplit⟩ := primitive_split δ σ T pad Cdata cdata Cs hδ hδ'
  let C := (Ct+Cb)*Cs+2*Cs*(Bp+Bb)*(Bp+Bm)+1
  have hC : 0<C := by unfold C;positivity
  refine ⟨C,hC,max Ns (max Np (max Nb (max Nm (max Nw Nd)))),?_⟩
  intro N hN hN2 f hf φ hφ t ht
  have hn1 : 1≤N := by omega
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hL : 1≤logScale N := outer_logScale_one_le hN2
  have hL0 : 0≤logScale N := by linarith
  have hτ : 0<avgTau δ N := by unfold avgTau;positivity
  have hq : 0≤charge N := by unfold charge;positivity
  have hc : 0<coreRadius δ N := by unfold coreRadius;positivity
  have hqc : 0≤charge N/coreRadius δ N := div_nonneg hq hc.le
  have hRτ : 0≤avgTau δ N*radiusR δ N := by unfold avgTau radiusR;positivity
  obtain ⟨m,hm,sh,hsh,K₀,hK₀,hodd₀,hSupp₀,hBound₀,hEq⟩ := hDec N (by omega) hN2
  obtain ⟨hτmax,hrτ,hwin⟩ := hW N (by omega)
  have hwin' := hwin t ht
  have htw : t∈paddedWindow T pad := hwin'.2.1 ⟨le_rfl,by linarith⟩
  haveI : IsProbabilityMeasure (markLaw f t) := (markLaw_facts hf t htw).1
  obtain ⟨hkc,hko,hkb⟩ := nearForce_properties δ σ χ hχ N hn1 hδ hσ (by linarith)
  have hPr := (primitive_transport hf hφ _ hkc hko hkb N (avgTau δ N) t hwin').1
  have hPP := hPr _ (by simp : primitiveP f φ (nearForce χ δ σ N) N (avgTau δ N) t ∈
    ({primitiveP f φ (nearForce χ δ σ N) N (avgTau δ N) t,primitiveB f φ (nearForce χ δ σ N) N (avgTau δ N) t}:Set (Phase→Phase→ℝ)))
  have hBB := hPr _ (by simp : primitiveB f φ (nearForce χ δ σ N) N (avgTau δ N) t ∈
    ({primitiveP f φ (nearForce χ δ σ N) N (avgTau δ N) t,primitiveB f φ (nearForce χ δ σ N) N (avgTau δ N) t}:Set (Phase→Phase→ℝ)))
  let κ := Cs*(coreRadius δ N)^(-2:ℝ)
  let r₀ := (N:ℝ)^(-5:ℝ)
  let tiny := (Ct+Cb)*charge N*κ*r₀
  have hTinyMean : (N:ℝ)*tiny≤(Ct+Cb)*Cs*(charge N/coreRadius δ N) := by
    have h := mul_le_mul_of_nonneg_left (tiny_mean_core δ N hn1 hδ) (show 0≤(Ct+Cb)*Cs by positivity)
    unfold tiny κ r₀
    nlinarith only [h]
  have hTinySup : tiny≤(Ct+Cb)*Cs*(charge N/coreRadius δ N) := by
    have hN1r : (1:ℝ)≤N := by exact_mod_cast hn1
    exact (le_mul_of_one_le_left (by unfold tiny κ r₀;positivity) hN1r).trans hTinyMean
  have htiny (z z' : Phase) : |primitiveP f φ K₀ N (avgTau δ N) t z z'|+
      avgTau δ N*|primitiveB f φ K₀ N (avgTau δ N) t z z'|≤tiny := by
    have h1 := hTiny f hf φ hφ t (avgTau δ N) r₀ hwin' (hτmax.trans (min_le_left _ _))
      (by unfold r₀;positivity) hrτ κ (by unfold κ;positivity) K₀ hodd₀ hSupp₀ hBound₀ N hn1 z z'
    have h2 := hTinyB f hf φ hφ t (avgTau δ N) r₀ hwin' (hτmax.trans (min_le_right _ _))
      (by unfold r₀;positivity) hrτ κ (by unfold κ;positivity) K₀ hodd₀ hSupp₀ hBound₀ N hn1 z z'
    unfold tiny
    linarith
  let I := fun (k : Fin m) (late : Bool) => shellVisit δ N late (sh k).r 4 φ t
  let U := fun k : Fin m => shellU δ N (sh k).r
  have hS (k : Fin m) : ShellSetting δ σ T pad Cdata cdata Cs N f φ t (sh k) := ⟨hN2,hf,hφ,ht,hsh k⟩
  have hU (k : Fin m) : 0≤U k := by unfold U shellU;have := (hsh k).1;positivity
  have hUI (k : Fin m) (late : Bool) (z z' : Phase) :
      0≤I k late z z' ∧ I k late z z'≤Bp ∧
      |shellPrimitive δ N late (sh k) f φ t z z'|+avgTau δ N*|shellB δ N late (sh k) f φ t z z'|≤
        (Bp+Bb)*U k*I k late z z' := by
    obtain ⟨h0,hi,hp⟩ := hP N f φ t late (sh k) (by omega) (hS k) z z'
    have hb := hB N f φ t late (sh k) (by omega) (hS k) z z'
    refine ⟨h0,hi,?_⟩
    change _≤(Bp+Bb)*shellU δ N (sh k).r*shellVisit δ N late (sh k).r 4 φ t z z'
    linarith
  let W := fun z z' : Phase => tiny+∑ k,∑ late : Bool,(Bp+Bb)*U k*I k late z z'
  have hdom (z z' : Phase) : nearPrimitiveAbs δ σ χ N f φ t z z'≤W z z' := by
    obtain ⟨hp,hb⟩ := hSplit N (by omega) hN2 f hf φ hφ t ht _ K₀ m sh hsh hK₀ hodd₀ hBound₀ hEq z z'
    exact (primitive_abs_partition δ σ χ N f φ t K₀ m sh z z' hτ.le hp hb).trans
      (add_le_add (htiny z z') (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun late _ => (hUI k late z z').2.2))
  have hsup (z z' : Phase) : W z z'≤C*logScale N*charge N/coreRadius δ N := by
    have hb (k : Fin m) (late : Bool) : (Bp+Bb)*U k*I k late z z'≤
        (Bp+Bb)*(charge N/coreRadius δ N)*Bp :=
      mul_le_mul (mul_le_mul_of_nonneg_left (shellU_le_core δ N hn1 _ (hsh k).1) (by positivity))
        (hUI k late z z').2.1 (hUI k late z z').1 (by positivity)
    have hs : (∑ k,∑ late : Bool,(Bp+Bb)*U k*I k late z z')≤(m:ℝ)*2*((Bp+Bb)*(charge N/coreRadius δ N)*Bp) := by
      refine (Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun late _ => hb k late).trans_eq ?_
      simp [Finset.sum_const,nsmul_eq_mul];ring
    have hm' := mul_le_mul_of_nonneg_right hm (show 0≤2*((Bp+Bb)*(charge N/coreRadius δ N)*Bp) by positivity)
    have hT := mul_le_mul_of_nonneg_right hL (show 0≤(Ct+Cb)*Cs*(charge N/coreRadius δ N) by positivity)
    have hBextra : 0≤2*Cs*(Bp+Bb)*Bm*logScale N*(charge N/coreRadius δ N) := by positivity
    unfold W C
    rw [mul_div_assoc]
    nlinarith only [hTinySup,hs,hm',hT,hBextra,show 0≤logScale N*(charge N/coreRadius δ N) by positivity]
  have hmeas : Measurable (Function.uncurry (nearPrimitiveAbs δ σ χ N f φ t)) :=
    hPP.1.abs.add (hBB.1.abs.const_mul _)
  have hnon (z z' : Phase) : 0≤nearPrimitiveAbs δ σ χ N f φ t z z' := by unfold nearPrimitiveAbs;positivity
  refine ⟨hmeas,fun z z' => ⟨hnon z z',(hdom z z').trans (hsup z z')⟩,?_⟩
  intro z
  have hInt : Integrable (nearPrimitiveAbs δ σ χ N f φ t z) (markLaw f t) := by
    unfold nearPrimitiveAbs
    exact (hPP.2.2 z).1.abs.add ((hBB.2.2 z).1.abs.const_mul _)
  refine ⟨hInt,?_⟩
  have hMean' (k : Fin m) (late : Bool) := hMean N f φ t late (sh k) (by omega) (hS k) z
  have hwi (k : Fin m) (late : Bool) : Integrable (fun z' => (Bp+Bb)*U k*I k late z z') (markLaw f t) :=
    (hMean' k late).1.const_mul _
  have hWint : Integrable (W z) (markLaw f t) := by
    exact (integrable_const tiny).add (integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun late _ => hwi k late)
  have hIneq := integral_mono hInt hWint (hdom z)
  have hIeq : (∫ z', W z z' ∂markLaw f t) = tiny+∑ k,∑ late : Bool,(Bp+Bb)*U k*(∫ z', I k late z z' ∂markLaw f t) := by
    unfold W
    rw [integral_add (integrable_const tiny) (integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun late _ => hwi k late),
      integral_const]
    simp only [probReal_univ,smul_eq_mul,one_mul]
    rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ fun late _ => hwi k late)]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_finsetSum _ fun late _ => hwi k late]
    exact Finset.sum_congr rfl fun late _ => integral_const_mul _ _
  rw [hIeq] at hIneq
  have hrow (k : Fin m) (late : Bool) : (N:ℝ)*((Bp+Bb)*U k*(∫ z',I k late z z' ∂markLaw f t))≤
      (Bp+Bb)*Bm*(avgTau δ N*radiusR δ N) := by
    have h := mul_le_mul_of_nonneg_left (hMean' k late).2 (mul_nonneg hn.le (mul_nonneg (by positivity : 0≤Bp+Bb) (hU k)))
    have he : (N:ℝ)*((Bp+Bb)*U k)*(Bm*shellMass δ N late (sh k).r/N) =
        (Bp+Bb)*Bm*(U k*shellMass δ N late (sh k).r) := by field_simp
    rw [he] at h
    exact (by nlinarith only [h] : (N:ℝ)*((Bp+Bb)*U k*(∫ z',I k late z z' ∂markLaw f t))≤
      (Bp+Bb)*Bm*(U k*shellMass δ N late (sh k).r)).trans
      (mul_le_mul_of_nonneg_left (shellU_mass_le δ N hn1 hδ late _ (hsh k).1 (hsh k).2.1) (by positivity))
  refine (mul_le_mul_of_nonneg_left hIneq hn.le).trans ?_
  rw [mul_add,Finset.mul_sum]
  simp only [Finset.mul_sum]
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun k _ => Finset.sum_le_sum (s:=Finset.univ) (fun late _ => hrow k late))
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul] at hs
  have hm' := mul_le_mul_of_nonneg_right hm (show 0≤2*((Bp+Bb)*Bm*(avgTau δ N*radiusR δ N)) by positivity)
  have hT := mul_le_mul_of_nonneg_right hL (show 0≤(Ct+Cb)*Cs*(charge N/coreRadius δ N) by positivity)
  have hs' : (∑ k,∑ late : Bool,(N:ℝ)*((Bp+Bb)*U k*(∫ z', I k late z z' ∂markLaw f t)))≤
      (m:ℝ)*(2*((Bp+Bb)*Bm*(avgTau δ N*radiusR δ N))) := by exact_mod_cast hs
  refine (add_le_add hTinyMean hs').trans ?_
  refine (add_le_add (by simpa only [one_mul] using hT) hm').trans ?_
  unfold C
  nlinarith only [
    show 0≤(Ct+Cb)*Cs*logScale N*(avgTau δ N*radiusR δ N) by positivity,
    show 0≤2*Cs*(Bp+Bb)*Bp*logScale N*(avgTau δ N*radiusR δ N) by positivity,
    show 0≤2*Cs*(Bp+Bb)*(Bp+Bm)*logScale N*(charge N/coreRadius δ N) by positivity,
    show 0≤logScale N*(charge N/coreRadius δ N+avgTau δ N*radiusR δ N) by positivity]


/-- CP4, exact deterministic crude bound. -/
theorem near_primitive_crude (δ σ T pad Cdata cdata : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0<δ) (hδ' : δ≤1/100) (hσ : 0<σ) (hσ' : σ<δ/2) :
    ∃ C : ℝ, 0<C ∧ ∃ N₀ : ℕ,∀ N≥N₀,2≤N →
      ∀ f,RepulsiveData T pad Cdata cdata f → ∀ φ,TransportsReference T pad f φ →
      ∀ t∈Icc 0 T,∀ z z' : Phase,
      |primitiveP f φ (nearForce χ δ σ N) N (avgTau δ N) t z z'|+
        avgTau δ N*|primitiveB f φ (nearForce χ δ σ N) N (avgTau δ N) t z z'|≤
        C*logScale N*charge N/coreRadius δ N := by
  obtain ⟨C,hC,N₀,h⟩ := near_primitive_moments δ σ T pad Cdata cdata χ hχ hδ hδ' hσ hσ'
  exact ⟨C,hC,N₀,fun N hN hN2 f hf φ hφ t ht z z' => (h N hN hN2 f hf φ hφ t ht).2.1 z z' |>.2⟩

end RepulsiveChaos.RestartRest
