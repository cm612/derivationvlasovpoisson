module
public import ChaosF.Section5.Proofs.CoefEnvelopeEvent
public import ChaosF.Section5.Proofs.CoefSelect
public import ChaosF.Section5.Proofs.CoefConstants
public import ChaosF.Section5.Proofs.CoefTransfer

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical ChaosF.S5

/-- The symmetric envelope version of coef_lists, for use when
the exterior impulse and full impulse must share one large list. -/
theorem coef_envelope_list (T pad Cf cf a CM : ℝ) (hp : 0 < pad) (hCf : 0 < Cf) (ha : 0 < a) :
    ∃ C : ℝ,0 < C ∧ ∃ k N₀ : ℕ,∀ E : Env,E.Good pad Cf cf → E.T=T → ∀ N ≥ N₀,2 ≤ N → ∀ t∈Icc 0 T,
      let U := coefEnvelope E N Cf CM t
      scH N < pad ∧ (∀ x y,0 ≤ U x y) ∧
      ∃ G : Set (Config N),SampleGood a 1 (productLaw E.f t N) G ∧ ∀ w∈G,
        ∃ D : Finset (Fin N),(D.card:ℝ) ≤ C*logScale N^k*likelihoodScale N ∧
          (∀ i∉D,((univ.filter fun j=>i≠j ∧ tStar N < U (w i) (w j)).card:ℝ) ≤ C*logScale N^k) ∧
          (∀ i∉D,∀ j≠i,U (w i) (w j) ≤ Real.sqrt (scH N/likelihoodScale N)) ∧
          ∑ i∈Dᶜ,∑ j∈(univ.erase i).filter (fun j=>tStar N < U (w i) (w j)),U (w i) (w j)^2 ≤ C*logScale N^k*scH N := by
  obtain ⟨C,Cr,Cs,hC,hCr,hCs,k,N₀,hG⟩ := coef_envelope_events T pad Cf cf a CM hp hCf ha
  obtain ⟨C',hC',m,hconst⟩ := coef_constants C Cr Cs Cf a hC hCr hCs hCf ha k
  refine ⟨C',hC',m,N₀,?_⟩
  intro E hE hET N hN h2 t ht U
  obtain ⟨hpad,hU,_,n,hn,G,hGp,hGw⟩ := hG E hE hET N hN h2 t ht
  let h := scH N
  let p := likelihoodScale N
  let L := logScale N
  obtain ⟨hh,_,_,_,hp',_,_,_,_,_,_,_,_⟩ := future_step_scales N h2
  obtain ⟨hts,_,_⟩ := coef_large_scales N h2
  have hL : 1 ≤ L := mid_logScale_one_le N h2
  refine ⟨hpad,fun x y=>(hU x y).1,G,hGp,?_⟩
  intro w hw
  obtain ⟨D₀,hD₀,hrow,hB,hV,hF⟩ := hGw w hw
  let B := univ.filter (fun i=>L^2 < ‖(w i).2‖)
  obtain ⟨D,_,hDc,_,hdeg,hcap,hsum⟩ := coef_select U w (fun x y=>(hU x y).1) (fun x y=>(hU x y).2)
    (tStar N) (h/p) (Cr*L^k) (C*L^3*h) (C*L^3*p) hts (div_nonneg hh.le hp'.le)
    (coef_tStar_cap N h2) (by positivity) D₀ B hrow n hV hF
  obtain ⟨hDc',hdeg',_,hsum'⟩ := hconst L p h n D₀.card B.card hL hp' hh (Nat.cast_nonneg _) hn
    (Nat.cast_nonneg _) hD₀ (Nat.cast_nonneg _) hB
  refine ⟨D,hDc.trans hDc',fun i hi=>(hdeg i hi).trans hdeg',?_,?_⟩
  · intro i hi j hj
    exact (Real.le_sqrt (hU _ _).1 (div_nonneg hh.le hp'.le)).2 (hcap i hi j hj.symm)
  · let R := fun i j=>i≠j ∧ tStar N < U (w i) (w j)
    have he (i : Fin N) : ((univ.erase i).filter (fun j=>tStar N < U (w i) (w j)))=univ.filter (R i) := by
      ext j; simp [R,ne_comm]
    simp_rw [he]
    have hsumEq : (∑ i∈Dᶜ,∑ j∈univ.filter (R i),U (w i) (w j)^2)=
      ∑ p∈univ.filter (fun p : Fin N×Fin N=>p.1∉D ∧ R p.1 p.2),U (w p.1) (w p.2)^2 := by
        convert coef_directed_sum D R (fun i j=>U (w i) (w j)^2) using 1
        · apply sum_congr rfl
          intro i _
          apply sum_congr
          · ext j; simp
          · intro j _; rfl
        · apply sum_congr
          · ext p; simp
          · intro p _; rfl
    rw [hsumEq]
    exact (hsum _ (fun p hp=>(mem_filter.mp hp).2)).trans hsum'

end ChaosF.Proofs
