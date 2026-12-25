module
public import ChaosF.Section7.Proofs.SignedFirstRepeatGlue
public import ChaosF.Section7.Proofs.SignedRepeatedGeometryRates
public import ChaosF.Section7.Proofs.SignedEdgeMassLog

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs Classical
open scoped ENNReal

set_option maxHeartbeats 1800000 in
/-- The repeated-source first moment before trading its polynomial margin
for either the linear or the diagonal quadratic normalization. -/
theorem signed_first_repeated_raw_budget (T pad Cf cf A K Dg : ℝ)
    (hCf : 0 ≤ Cf) (hA₀ : 0<A) (hK : 0 ≤ K) (hDg : 0 ≤ Dg) :
    ∃ C₀ : ℝ, 0<C₀ ∧ ∀ {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (hχ : RepulsiveChaos.RadialCutoff χ) (P : Prof) (Bs : ℕ → ℝ)
    (h : F.Setup L.I.a P Bs T pad Cf cf N) {Λ δ : ℝ} (hL : L.Ok F Λ) (hΛ : 0  ≤  Λ)
    (hpad : scTau N  ≤  pad/2) (hA : 0 < A) (ha : L.I.a∈paddedWindow F.E.T pad)
    (hW : Icc L.I.a (L.T'+δ) ⊆ paddedWindow F.E.T pad)
    (hsmall : Cf*(L.T'+δ-L.I.a)^2  ≤  1/4)
    (hτsmall : Cf*scTau N^2  ≤  1/8)
    (hscale : 2*Cf*scTau N*(4*scYv N)  ≤  (4*scUv N)/4)
    (hδ : 0 < δ) (hδR : 2*(logScale N^2+Cf*(L.T'+δ-L.I.a))*δ  ≤  A*scRf N)
    (he : 0 < F.E.ε N) (hh : 0 < L.I.h) (hd : 0 < rr L)
    (b : ℝ) (hb : 2*rr L  ≤  b) (k : ℕ) (hk : b/rr L  ≤  (2:ℝ)^k)
    (hR : 0 < scRf N) (hR₁ : scRf N  ≤  1) (l : ℕ) (hl : 1/scRf N  ≤  (2:ℝ)^l)
    (μ : Measure Phase) [IsProbabilityMeasure μ]
    (hμ : μ  ≤  ENNReal.ofReal K • RepulsiveChaos.markLaw F.E.f L.I.a)
    (hOuter : L.Outer) (hb₀ : b ≤ 1) (n : ℕ) (hn : 1 ≤ n)
    (hk' : (k:ℝ)+1 ≤ Dg*logScale N) (hl' : (l:ℝ)+1 ≤ Dg*logScale N)
    (hδ' : A*scRf N/δ ≤ Dg*logScale N^2),
    let Bp := charge N/scRf N^2
    let B := fun u => outForce χ F.E.ζ (F.E.ε N) (rr L) u-outForce χ F.E.ζ (F.E.ε N) b u
    let X := fun x y => signedKernelImpulse F L B x y
    let ν := Measure.pi fun _ : Fin N => μ
    ∃ G : Set (Config N), MeasurableSet G ∧ ν Gᶜ  ≤  4*ENNReal.ofReal (Real.exp (-(n:ℝ))) ∧
      ∀ Z∈G, ∀ S : Finset (Fin N), F.Coarse L.I.a Z A Λ S →
      let I := Finset.univ.filter (fun t : Fin 3 → Fin N => Function.Injective t)
      let w := fun t : Fin 3 → Fin N => signedVisitRow (F:=F) L A Z S (t 0) (t 1) *
          signedRetainedEdge (F:=F) L A Z S .suffix (t 0) (t 2)
      let R := fun (t : Fin 3 → Fin N) (s : Fin 3) => (∑ j ∈ (Finset.univ.image t).erase (t s), min (T0 L) ‖X (Z (t s)) (Z j)‖)
      Bp*(∑ t∈I, w t*(R t 0+R t 2)) ≤ C₀*logScale N^6*((N:ℝ)*scTau N^2*charge N)+72*((n:ℝ)*Λ^2*Bp*T0 L) := by
  let M := coarseMassK Cf cf
  let C := 4*K*(M+4096*Cf*RepulsiveChaos.spatialBallConstant^2)
  have hM : 0 ≤ M := coarseMassK_nonneg Cf cf hCf
  have hC : 0 ≤ C := by unfold C; positivity
  obtain ⟨Ce,hCe,hEdge⟩ := signed_edge_mass_log A K Cf cf hA₀.le hK hCf
  let U := 1+800*Dg^2*C*A^2+100*Dg*(K*M+8*Dg*C)+Ce
  have hU : 0<U := by unfold U; positivity
  refine ⟨4*(2*Real.exp 1*U^2),by positivity,?_⟩
  intro F N L χ hχ P Bs h Λ δ hL hΛ hpad hA ha hW hsmall hτsmall hscale
    hδ hδR he hh hd b hb k hk hR hR₁ l hl μ hμprob hμ hOuter hb₀ n hn hk' hl' hδ'
  dsimp only
  let q := charge N
  let τ := scTau N
  let R₀ := scRf N
  let ℓ := logScale N
  let Bp := q/R₀^2
  let W₀ := (N:ℝ)*τ^2*q
  let p := T0 L
  let B := fun u => outForce χ F.E.ζ (F.E.ε N) (rr L) u-outForce χ F.E.ζ (F.E.ε N) b u
  let X := fun x y => signedKernelImpulse F L B x y
  have hn₀ : (0:ℝ)<N := by exact_mod_cast (show 0<N by have := h.two; omega)
  have hq : 0<q := by unfold q charge; positivity
  have hBp : 0<Bp := by unfold Bp R₀; positivity
  have hτ : 0<τ := by unfold τ scTau powScale; positivity
  obtain ⟨_,_,_,hτ₁,_,_,_,_,_,_,_,hℓ,_⟩ := coarse_scale_bounds N h.two
  have hℓ₀ : 0 ≤ ℓ := by linarith
  have hℓ₁ : 1 ≤ ℓ := hℓ
  have hℓ₂ : 1 ≤ ℓ^2 := one_le_pow₀ hℓ
  have hℓ₃ : 1 ≤ ℓ^3 := one_le_pow₀ hℓ
  have hℓ₆ : 1 ≤ ℓ^6 := one_le_pow₀ hℓ
  have hp : 0 ≤ p := by unfold p T0 scGam powScale Restart.sq; positivity
  have hW₀ : 0 ≤ W₀ := by unfold W₀; positivity
  have hA₁ : 0 ≤ L.sq := Real.sqrt_nonneg _
  have hb' : b∈Icc (0:ℝ) 1 := ⟨by linarith,hb₀⟩
  obtain ⟨G,hG,hGp,hRep⟩ := signed_first_near_repeat_event L χ hχ P Bs T pad Cf cf A h hL hΛ hpad hA ha
    hW hsmall hτsmall hscale hδ hδR he hh hd b hb k hk hR hR₁ l hl μ K hK hμ p hp n hn
  refine ⟨G,hG,hGp,?_⟩
  intro Z hZG S hS
  let I := Finset.univ.filter (fun t : Fin 3 → Fin N => Function.Injective t)
  let w := fun t : Fin 3 → Fin N => signedVisitRow (F:=F) L A Z S (t 0) (t 1) *
    signedRetainedEdge (F:=F) L A Z S .suffix (t 0) (t 2)
  let r := (![0,0,2,2] : Fin 4 → Fin 3)
  let s := (![1,2,1,0] : Fin 4 → Fin 3)
  let V := ((k:ℝ)+1)*((100*q)*(2*(A*R₀)/δ)*C*(2*(A*R₀))^2)
  let hI := L.I.b-L.I.a
  let hJ := L.T'-L.I.b
  let H := (q*τ)*hJ*(((k:ℝ)+1)*(100*q*K*M*b)*hI)+
      ((k:ℝ)+1)*((l:ℝ)+1)*(100*q*(8*(q*τ))*C)
  let j := signedEdgeCost N A K Cf cf .visit
  let h₀ := signedEdgeCost N A K Cf cf .suffix
  have hI₀ : 0 ≤ hI := sub_nonneg.mpr hL.order
  have hJ₀ : 0 ≤ hJ := sub_nonneg.mpr hL.suffix
  have hℓτ : L.ℓ=τ := hOuter.2.2.1
  have hTτ : L.T'-L.I.a ≤ τ := hL.suffix_len.trans_eq hℓτ
  have hI₁ : hI ≤ 1 := by unfold hI; linarith [hL.suffix]
  have hJ₁ : hJ ≤ 1 := by unfold hJ; linarith [hL.order]
  have hV₀ : 0 ≤ V := by unfold V; positivity
  have hH₀ : 0 ≤ H := by have hbR := hb'.1; unfold H; positivity
  have hJb := hEdge N h.two SignedEdgeKind.visit
  have hHb := hEdge N h.two SignedEdgeKind.suffix
  have hGeo := signed_repeated_geometry_rates q τ R₀ A C K M b δ (Dg*ℓ^2) hI hJ
    hq.le hτ.le hR hA hC hK hM hb' ⟨hI₀,hI₁⟩ ⟨hJ₀,hJ₁⟩ hδ hδ' k l
  have hU₁ : 800*Dg^2*C*A^2 ≤ U := by
    unfold U
    have ha' : 0 ≤ 100*Dg*(K*M+8*Dg*C) := by positivity
    linarith
  have hU₂ : 100*Dg*(K*M+8*Dg*C) ≤ U := by
    unfold U
    have ha' : 0 ≤ 800*Dg^2*C*A^2 := by positivity
    linarith
  have hU₃ : Ce ≤ U := by
    unfold U
    have ha' : 0 ≤ 800*Dg^2*C*A^2 := by positivity
    have ha'' : 0 ≤ 100*Dg*(K*M+8*Dg*C) := by positivity
    linarith
  have hV' : V ≤ (U*ℓ^3)*q*R₀^2 := by
    refine hGeo.1.trans ?_
    calc
      _  ≤  (800*(Dg*ℓ)*(Dg*ℓ^2)*C*A^2)*q*R₀^2 := by gcongr
      _ = (800*Dg^2*C*A^2)*ℓ^3*q*R₀^2 := by ring
      _  ≤  _ := by gcongr
  have hH' : H ≤ (U*ℓ^3)*q^2*τ := by
    refine hGeo.2.trans ?_
    calc
      _  ≤  (100*(Dg*ℓ)*(K*M*ℓ+8*(Dg*ℓ)*C))*q^2*τ := by
        have hKM : K*M ≤ K*M*ℓ := le_mul_of_one_le_right (by positivity) hℓ
        gcongr
      _ = (100*Dg*(K*M+8*Dg*C))*ℓ^2*q^2*τ := by ring
      _  ≤  (U*ℓ^3)*q^2*τ := by
        have hℓ₂₃ : ℓ^2 ≤ ℓ^3 := pow_le_pow_right₀ hℓ (by decide)
        gcongr
  have hJ' : j ≤ (U*ℓ^3)*τ*R₀^2 := by
    refine hJb.2.2.trans ?_
    change Ce*ℓ^2*(τ*R₀^2) ≤ _
    rw [←mul_assoc]
    have hℓ₂₃ : ℓ^2 ≤ ℓ^3 := pow_le_pow_right₀ hℓ (by decide)
    gcongr
  have hH'' : h₀ ≤ (U*ℓ^3)*q*τ^2 := by
    refine hHb.2.2.trans ?_
    change Ce*ℓ^2*(q*τ^2) ≤ _
    rw [←mul_assoc]
    have hℓ₂₃ : ℓ^2 ≤ ℓ^3 := pow_le_pow_right₀ hℓ (by decide)
    gcongr
  have hnorm : (N:ℝ)*q=1 := (coarse_scale_bounds N h.two).2.2.2.2.2.2.1
  let F₀ := U*ℓ^3
  have hVs : (N:ℝ)^3*Bp*(V*h₀) ≤ F₀^2*W₀ := by
    calc
      _ ≤ (N:ℝ)^3*Bp*((F₀*q*R₀^2)*(F₀*q*τ^2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hV' hH'' hHb.1 (by unfold F₀; positivity)) (by positivity)
      _ = F₀^2*W₀*((N:ℝ)*q)^2 := by unfold Bp W₀; field_simp [show R₀ ≠ 0 from hR.ne'] <;> ring
      _ = _ := by rw [hnorm,one_pow,mul_one]
  have hHj : (N:ℝ)^3*Bp*(H*j) ≤ F₀^2*W₀ := by
    calc
      _ ≤ (N:ℝ)^3*Bp*((F₀*q^2*τ)*(F₀*τ*R₀^2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hH' hJ' hJb.1 (by unfold F₀; positivity)) (by positivity)
      _ = F₀^2*W₀*((N:ℝ)*q)^2 := by unfold Bp W₀; field_simp [show R₀ ≠ 0 from hR.ne'] <;> ring
      _ = _ := by rw [hnorm,one_pow,mul_one]
  have hVolI : (volume (Icc L.I.a L.I.b)).toReal=hI := by
    rw [Real.volume_Icc,ENNReal.toReal_ofReal hI₀]
  have hVolJ : (volume (Icc L.I.b L.T')).toReal=hJ := by
    rw [Real.volume_Icc,ENNReal.toReal_ofReal hJ₀]
  let PV := ((k+1:ℕ):ℝ≥0∞)*ENNReal.ofReal
    ((100*q)*(2*(A*R₀)/δ)*C*(2*(A*R₀))^2)
  let PH := ENNReal.ofReal (q*τ)*volume (Icc L.I.b L.T') *
      (((k+1:ℕ):ℝ≥0∞)*ENNReal.ofReal (100*q*K*M*b)*volume (Icc L.I.a L.I.b)) +
      ((k+1:ℕ):ℝ≥0∞)*(l+1:ℕ)*ENNReal.ofReal (100*q*(8*(q*τ))*C)
  have hcast (v : ℕ) : ((v:ℝ≥0∞)+1).toReal=(v:ℝ)+1 := by
    rw [ENNReal.toReal_add (by simp) (by simp),ENNReal.toReal_natCast,ENNReal.toReal_one]
  have hPV : PV.toReal=V := by
    simp only [PV,V,ENNReal.toReal_mul,Nat.cast_add,Nat.cast_one,hcast]
    rw [ENNReal.toReal_ofReal (by positivity)]
  have hPH : PH.toReal=H := by
    unfold PH H
    rw [ENNReal.toReal_add (by finiteness) (by finiteness)]
    simp only [ENNReal.toReal_mul,Nat.cast_add,Nat.cast_one,hcast,hVolI,hVolJ]
    rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ q*τ),
      ENNReal.toReal_ofReal (by have := hb'.1; positivity : 0 ≤ 100*q*K*M*b),
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 100*q*(8*(q*τ))*C)]
  let Jm := (![PV*ENNReal.ofReal h₀, PH*ENNReal.ofReal j, PV*ENNReal.ofReal h₀,
    ENNReal.ofReal j*PH] : Fin 4 → ℝ≥0∞)
  have hprice (i : Fin 4) : Bp*((N:ℝ)^3*(Jm i).toReal) ≤ (U*ℓ^3)^2*W₀ := by
    fin_cases i
    · change Bp*((N:ℝ)^3*(PV*ENNReal.ofReal h₀).toReal) ≤ _
      rw [ENNReal.toReal_mul,hPV,ENNReal.toReal_ofReal hHb.1,mul_left_comm Bp,←mul_assoc]
      exact hVs
    · change Bp*((N:ℝ)^3*(PH*ENNReal.ofReal j).toReal) ≤ _
      rw [ENNReal.toReal_mul,hPH,ENNReal.toReal_ofReal hJb.1,mul_left_comm Bp,←mul_assoc]
      exact hHj
    · change Bp*((N:ℝ)^3*(PV*ENNReal.ofReal h₀).toReal) ≤ _
      rw [ENNReal.toReal_mul,hPV,ENNReal.toReal_ofReal hHb.1,mul_left_comm Bp,←mul_assoc]
      exact hVs
    · change Bp*((N:ℝ)^3*(ENNReal.ofReal j*PH).toReal) ≤ _
      rw [ENNReal.toReal_mul,hPH,ENNReal.toReal_ofReal hJb.1,mul_comm j H,mul_left_comm Bp,←mul_assoc]
      exact hHj
  have htest (i : Fin 4) : Bp*(∑ t∈I, w t*min p ‖X (Z (t (r i))) (Z (t (s i)))‖)  ≤ 
      (2*Real.exp 1*U^2)*ℓ^6*W₀+18*((n:ℝ)*Λ^2*Bp*p) := by
    have hraw := hRep Z hZG S hS (fun _ => 1) (fun _ => ⟨zero_le_one,le_rfl⟩) i
    have ht : (∑ t∈I, w t*min p ‖X (Z (t (r i))) (Z (t (s i)))‖) ≤ 
        2*Real.exp 1*((N:ℝ)^3*(Jm i).toReal)+2*(n:ℝ)*3*(3*Λ^2*p) := by
      simpa only [I,Finset.sum_filter,one_mul,w,X,r,s,Jm,p,q,τ,C,M,R₀,PV,PH,j,h₀,Function.comp_apply] using hraw
    calc
      _  ≤  Bp*(2*Real.exp 1*((N:ℝ)^3*(Jm i).toReal)+2*(n:ℝ)*3*(3*Λ^2*p)) :=
        mul_le_mul_of_nonneg_left ht hBp.le
      _ = (2*Real.exp 1)*(Bp*((N:ℝ)^3*(Jm i).toReal))+18*((n:ℝ)*Λ^2*Bp*p) := by ring
      _ ≤ (2*Real.exp 1)*((U*ℓ^3)^2*W₀)+18*((n:ℝ)*Λ^2*Bp*p) :=
        add_le_add (mul_le_mul_of_nonneg_left (hprice i) (by positivity)) le_rfl
      _ = _ := by ring
  have hall := signed_first_repeat_combined (fun i j => X (Z i) (Z j)) p (fun t => Bp*w t)
    (fun _ => (2*Real.exp 1*U^2)*ℓ^6*W₀+18*((n:ℝ)*Λ^2*Bp*p))
  dsimp only at hall
  refine (show Bp*(∑ t∈I, w t*((∑ j∈(Finset.univ.image t).erase (t 0), min p ‖X (Z (t 0)) (Z j)‖)+
      ∑ j∈(Finset.univ.image t).erase (t 2), min p ‖X (Z (t 2)) (Z j)‖)) ≤ _ from ?_)
  simp only [Finset.mul_sum,mul_assoc] at hall ⊢
  have hsum := hall (fun i => by simpa only [Finset.mul_sum,mul_assoc,I,r,s] using htest i)
  refine hsum.trans_eq ?_
  rw [Fin.sum_univ_four]
  ring

end ChaosF.S7
