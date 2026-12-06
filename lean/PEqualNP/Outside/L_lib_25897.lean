import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_25897_aux

def rows : List (List Nat) := [[1,2,4],[7,2,4],[7,2,5],[6,2,5],[9,10,0],[8,11,6],[8,10,12],[13,14,16],[9,11,18],[19,14,16],[21,22,14],[20,23,17],[20,22,24],[25,26,28],[21,23,30],[31,26,28],[33,34,26],[32,35,29],[32,34,36],[37,38,40],[33,35,42],[43,38,40],[45,46,38],[44,47,41],[49,50,41],[48,51,38],[44,46,52],[53,54,56],[45,47,58],[59,54,56],[48,50,7],[6,55,56],[48,50,60],[61,54,57]]

def lit (i : Nat) := (rows.getD (i / 3) []).getD (i % 3) 0
def orig (i : Nat) := lit i / 2
def signBit (l : Nat) := l % 2 == 1
def img (f : Nat → Nat) (l : Nat) :=
  2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2

def nae (r : List Nat) (A : Nat → Bool) : Prop :=
  ∃ p : Nat, p < r.length ∧ ∃ q : Nat, q < r.length ∧
    (A (r.getD p 0 / 2) != signBit (r.getD p 0)) ≠
    (A (r.getD q 0 / 2) != signBit (r.getD q 0))

def good (X : Nat → Bool) (d : Nat) : Prop :=
  ∀ b : Bool, ∃ p : Nat, p < 3 ∧
    (X (3*d+p) != signBit (lit (3*d+p))) = b

theorem rowLen {d : Nat} (hd : d < 34) : (rows.getD d []).length = 3 := by
  have ok : ((List.range 34).all fun i => (rows.getD i []).length == 3) = true := by decide +kernel
  exact eq_of_beq (List.all_eq_true.mp ok d (List.mem_range.mpr hd))

theorem pullLen {r : List Nat} {f : Nat → Nat} {d : Nat} (hd : d < 34)
    (hr : r.map (img f) = rows.getD d []) : r.length = 3 := by
  simpa only [List.length_map] using (congrArg List.length hr).trans (rowLen hd)

theorem atPos {r : List Nat} {f : Nat → Nat} {d p : Nat} (hd : d < 34)
    (hr : r.map (img f) = rows.getD d []) (hp : p < 3) :
    img f (r.getD p 0) = lit (3*d+p) := by
  have h : p < r.length := by rw [pullLen hd hr]; exact hp
  unfold lit
  rw [show (3*d+p)/3 = d by omega, show (3*d+p)%3 = p by omega, ← hr]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]
  rfl

theorem atVar {r : List Nat} {f : Nat → Nat} {d p : Nat} (hd : d < 34)
    (hr : r.map (img f) = rows.getD d []) (hp : p < 3) :
    f (r.getD p 0 / 2) / 2 = orig (3*d+p) := by
  unfold orig
  rw [← atPos hd hr hp]
  unfold img
  omega

theorem xorSign (a l : Nat) (b : Bool) :
    ((b != signBit a) != signBit l) =
    (b != signBit (2 * (a / 2) + (a % 2 + l % 2) % 2)) := by
  unfold signBit
  rw [show (2 * (a / 2) + (a % 2 + l % 2) % 2) % 2 = (a % 2 + l % 2) % 2 by omega]
  rcases (show a % 2 = 0 ∨ a % 2 = 1 by omega) with ha | ha <;>
    rcases (show l % 2 = 0 ∨ l % 2 = 1 by omega) with hl | hl <;>
    rw [ha, hl] <;> cases b <;> decide

theorem liftRow {r : List Nat} {f : Nat → Nat} {d : Nat} (hd : d < 34)
    (hr : r.map (img f) = rows.getD d []) (B X : Nat → Bool)
    (hx : ∀ p, p < 3 → B (r.getD p 0 / 2) = X (3*d+p)) (hg : good X d) :
    nae r (fun w => B w != signBit (f w)) := by
  have aux (p : Nat) (hp : p < 3) :
      ((B (r.getD p 0 / 2) != signBit (f (r.getD p 0 / 2))) != signBit (r.getD p 0)) =
      (X (3*d+p) != signBit (lit (3*d+p))) := by
    rw [xorSign, hx p hp, ← atPos hd hr hp]
    rfl
  obtain ⟨p, hp, ep⟩ := hg false
  obtain ⟨q, hq, eq⟩ := hg true
  refine ⟨p, by rw [pullLen hd hr]; exact hp, q, by rw [pullLen hd hr]; exact hq, ?_⟩
  rw [aux p hp, aux q hq, ep, eq]
  decide

def deletion : List Nat := [1312688174,1312688168,1312688172,1312688170,1082263568,1082263584,1082263552,1082263616,1082263488,1082262976,1082263744,1082263872,1082261824,1082265920,1082257728,1082224960,1082274112,1082282304,1082151232,1082413376,373051712,1079791936,1082937664,1083461952,353653056,353128768,1075073344,1142182208,1087656256,1544835392,387207488,1276399936,336875840,1410617664]

def testRow (X : Nat → Bool) (d : Nat) (b : Bool) :=
  (List.range 3).any fun p => (X (3*d+p) != signBit (lit (3*d+p))) == b

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem deletionCheck :
    ((List.range 34).all fun k => (List.range 34).all fun d =>
      let X := fun i => (deletion.getD k 0).testBit (orig i)
      d == k || (testRow X d false && testRow X d true)) = true := by decide +kernel

theorem deletionGood {k d : Nat} (hk : k < 34) (hd : d < 34) (hne : d ≠ k) :
    good (fun i => (deletion.getD k 0).testBit (orig i)) d := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp deletionCheck k (List.mem_range.mpr hk))
    d (List.mem_range.mpr hd)
  simp only [Bool.or_eq_true, beq_iff_eq, hne, false_or, Bool.and_eq_true] at h
  intro b
  have ht : testRow (fun i => (deletion.getD k 0).testBit (orig i)) d b = true := by
    cases b
    · exact h.1
    · exact h.2
  obtain ⟨p,hp,e⟩ := List.any_eq_true.mp ht
  exact ⟨p, List.mem_range.mp hp, eq_of_beq e⟩

theorem inverseIndex {n : Nat} (hn : n ≤ 34) (t : Nat → Nat)
    (hs : ∀ d, d < 34 → ∃ c, c < n ∧ t c = d) :
    n = 34 ∧ ∃ u : Nat → Nat, (∀ d, d < 34 → u d < n ∧ t (u d) = d) ∧
      (∀ c, c < n → u (t c) = c) := by
  have h : ∀ d, ∃ c, d < 34 → c < n ∧ t c = d := by
    intro d
    by_cases hd : d < 34
    · obtain ⟨c, hc⟩ := hs d hd
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun e => False.elim (hd e)⟩
  obtain ⟨u, hu⟩ := Classical.axiomOfChoice h
  have nd : ((List.range 34).map u).Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ List.nodup_range
    intro a b ha hb ne e
    exact ne (((hu a (List.mem_range.mp ha)).2.symm.trans (congrArg t e)).trans
      (hu b (List.mem_range.mp hb)).2)
  have sub : (List.range 34).map u ⊆ List.range n := by
    intro c hc
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hc
    exact List.mem_range.mpr (hu d (List.mem_range.mp hd)).1
  have lo := nd.length_le_of_subset sub
  simp only [List.length_map, List.length_range] at lo
  refine ⟨by omega, u, hu, ?_⟩
  intro c hc
  by_cases hm : c ∈ (List.range 34).map u
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hm
    rw [(hu d (List.mem_range.mp hd)).2]
  · have sub' : c :: (List.range 34).map u ⊆ List.range n := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hh
      · exact List.mem_range.mpr hc
      · exact sub hh
    have hlen := (List.nodup_cons.mpr ⟨hm, nd⟩).length_le_of_subset sub'
    simp only [List.length_cons, List.length_map, List.length_range] at hlen
    omega

def impossibleColoring (v : Nat → Nat) : Prop :=
  ∀ B : Nat → Bool, ¬ ∀ d, d < 34 → good (fun i => B (v i)) d

theorem toPositions (C : List (List Nat)) (f : Nat → Nat) (hn : C.length ≤ 34)
    (covers : ∀ w, w < C.length → ∃ c, c < C.length ∧
      ∃ p, p < (C.getD c []).length ∧ (C.getD c []).getD p 0 / 2 = w)
    (bad : ¬ ∃ A, ∀ c, c < C.length → nae (C.getD c []) A)
    (maps : ∀ c, c < C.length → ∃ d, d < 34 ∧ (C.getD c []).map (img f) = rows.getD d []) :
    ∃ v : Nat → Nat, (∀ i, i < 102 → f (v i) / 2 = orig i) ∧
      (∀ w, w < 34 → ∃ i, i < 102 ∧ v i = w) ∧ impossibleColoring v := by
  have h : ∀ c, ∃ d, c < C.length → d < 34 ∧ (C.getD c []).map (img f) = rows.getD d [] := by
    intro c
    by_cases hc : c < C.length
    · obtain ⟨d, hd⟩ := maps c hc
      exact ⟨d, fun _ => hd⟩
    · exact ⟨0, fun e => False.elim (hc e)⟩
  obtain ⟨t, ht⟩ := Classical.axiomOfChoice h
  have sur : ∀ k, k < 34 → ∃ c, c < C.length ∧ t c = k := by
    intro k hk
    apply Classical.byContradiction
    intro miss
    let B := fun w => (deletion.getD k 0).testBit (f w / 2)
    apply bad
    refine ⟨fun w => B w != signBit (f w), ?_⟩
    intro c hc
    obtain ⟨hd, hr⟩ := ht c hc
    refine liftRow hd hr B _ ?_ (deletionGood hk hd (fun e => miss ⟨c, hc, e⟩))
    intro p hp
    dsimp only [B]
    rw [atVar hd hr hp]
  obtain ⟨len, u, hu, ut⟩ := inverseIndex hn t sur
  let v := fun i : Nat => (C.getD (u (i/3)) []).getD (i%3) 0 / 2
  have pos (d p : Nat) (hp : p < 3) :
      v (3*d+p) = (C.getD (u d) []).getD p 0 / 2 := by
    dsimp only [v]
    rw [show (3*d+p)/3 = d by omega, show (3*d+p)%3 = p by omega]
  have mapped (d : Nat) (hd : d < 34) : (C.getD (u d) []).map (img f) = rows.getD d [] := by
    have e := (ht (u d) (hu d hd).1).2
    rw [(hu d hd).2] at e
    exact e
  refine ⟨v, ?_, ?_, ?_⟩
  · intro i hi
    have hd : i/3 < 34 := by omega
    have hp : i%3 < 3 := by omega
    have e := atVar hd (mapped _ hd) hp
    rw [show 3*(i/3)+i%3 = i by omega] at e
    exact e
  · intro w hw
    obtain ⟨c,hc,p,hp,e⟩ := covers w (by omega)
    obtain ⟨hd,hr⟩ := ht c hc
    rw [pullLen hd hr] at hp
    refine ⟨3*t c+p, by omega, ?_⟩
    rw [pos _ _ hp, ut c hc, e]
  · intro B hg
    apply bad
    refine ⟨fun w => B w != signBit (f w), ?_⟩
    intro c hc
    obtain ⟨hd,hr⟩ := ht c hc
    refine liftRow hd hr B _ ?_ (hg _ hd)
    intro p hp
    rw [pos _ _ hp, ut c hc]

def groups : List (List Nat) := [[0,14],[1,4,7,10],[2,5,8,11],[3,6,9,17,92,93],[12,15,18,24],[13,16,19,25],[20,21],[22,28,32],[23,29,35],[26,27],[30,33,36,42],[31,34,37,43],[38,39],[40,46,50],[41,47,53],[44,45],[48,51,54,60],[49,52,55,61],[56,57],[58,64,68,77],[59,65,71,74],[62,63],[66,69,78,84],[67,70,79,85],[72,75,90,96],[73,76,91,97],[80,81],[82,88,94,100],[83,89,95,101],[86,87],[98,99]]

theorem inGroup {i : Nat} (hi : i < 102) : i ∈ groups.getD (orig i) [] := by
  have h : ((List.range 102).all fun j => (groups.getD (orig j) []).contains j) = true := by
    decide +kernel
  exact List.contains_iff_mem.mp (List.all_eq_true.mp h i (List.mem_range.mpr hi))

def fixes (bits holes d : Nat) (b : Bool) : Bool :=
  (List.range 3).any fun p =>
    let i := 3*d+p
    !holes.testBit i && ((bits.testBit i != signBit (lit i)) == b)

def certificate (bits holes : Nat) (E : List (Nat × Nat)) : Bool :=
  ((List.range 34).all fun d => fixes bits holes d false && fixes bits holes d true) &&
  (List.range 102).all fun i => holes.testBit i || bits.testBit i ||
    (groups.getD (orig i) []).all fun j =>
      holes.testBit j || !bits.testBit j || E.contains (i,j)

def clash (v : Nat → Nat) : List (Nat × Nat) → Prop
  | [] => False
  | (i,j) :: es => v i = v j ∨ clash v es

theorem hasClash {v : Nat → Nat} {i j : Nat} {es : List (Nat × Nat)}
    (hm : (i,j) ∈ es) (he : v i = v j) : clash v es := by
  induction es with
  | nil => simp at hm
  | cons e es ih =>
    rcases List.mem_cons.mp hm with rfl | h
    · exact Or.inl he
    · exact Or.inr (ih h)

theorem forcePair {v f : Nat → Nat} (hv : ∀ i, i < 102 → f (v i) / 2 = orig i)
    (hbad : impossibleColoring v) (bits holes : Nat) (E : List (Nat × Nat))
    (ok : certificate bits holes E = true) : clash v E := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨rowsOk,edgesOk⟩ := Bool.and_eq_true_iff.mp ok
  let B := fun w => (List.range 102).any fun j =>
    v j == w && !holes.testBit j && bits.testBit j
  have agree (i : Nat) (hi : i < 102) (h : holes.testBit i = false) : B (v i) = bits.testBit i := by
    cases e : bits.testBit i with
    | true =>
      exact List.any_eq_true.mpr ⟨i, List.mem_range.mpr hi, by simp [h,e]⟩
    | false =>
      apply Bool.eq_false_iff.mpr
      intro hit
      obtain ⟨j,hj,hjv⟩ := List.any_eq_true.mp hit
      simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hjv
      have same : orig i = orig j := by
        rw [← hv i hi, ← hv j (List.mem_range.mp hj), hjv.1.1]
      have he := List.all_eq_true.mp edgesOk i (List.mem_range.mpr hi)
      simp only [h, e, Bool.false_or] at he
      rw [same] at he
      have hm := List.all_eq_true.mp he j (inGroup (List.mem_range.mp hj))
      simp only [hjv.1.2, hjv.2, Bool.not_true, Bool.false_or] at hm
      exact hn (hasClash (List.contains_iff_mem.mp hm) hjv.1.1.symm)
  apply hbad B
  intro d hd b
  have hr := Bool.and_eq_true_iff.mp (List.all_eq_true.mp rowsOk d (List.mem_range.mpr hd))
  have hf : fixes bits holes d b = true := by
    cases b
    · exact hr.1
    · exact hr.2
  obtain ⟨p,hp,hb⟩ := List.any_eq_true.mp hf
  have hp' := List.mem_range.mp hp
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hb
  refine ⟨p,hp',?_⟩
  dsimp only
  rw [agree _ (by omega) hb.1]
  exact hb.2

def agrees (v : Nat → Nat) : List (Nat × Nat) → Prop
  | [] => True
  | (i,j) :: es => v i = v j ∧ agrees v es

theorem agreeMem {v : Nat → Nat} {es : List (Nat × Nat)} {e : Nat × Nat}
    (h : agrees v es) (hm : e ∈ es) : v e.1 = v e.2 := by
  induction es with
  | nil => simp at hm
  | cons a es ih =>
    rcases List.mem_cons.mp hm with rfl | hm
    · exact h.1
    · exact ih h.2 hm

def coversBy (domain reps : List Nat) (edges : List (Nat × Nat)) :=
  domain.all fun i => reps.contains i ||
    edges.any fun e => e.1 == i && reps.contains e.2

theorem shrink {domain reps : List Nat} {edges : List (Nat × Nat)} {v : Nat → Nat}
    (hc : coversBy domain reps edges = true) (ha : agrees v edges) :
    domain.map v ⊆ reps.map v := by
  intro x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
  rcases Bool.or_eq_true_iff.mp (List.all_eq_true.mp hc i hi) with hr | he
  · exact List.mem_map.mpr ⟨i, List.contains_iff_mem.mp hr, rfl⟩
  · obtain ⟨e,hm,hh⟩ := List.any_eq_true.mp he
    obtain ⟨ei,er⟩ := Bool.and_eq_true_iff.mp hh
    exact List.mem_map.mpr ⟨e.2, List.contains_iff_mem.mp er,
      (agreeMem ha hm).symm.trans (congrArg v (eq_of_beq ei))⟩

def initial : List (Nat × Nat) := [(14,0),(7,1),(10,4),(11,2),(8,5),(17,3),(18,12),(15,12),(24,12),(19,13),(16,13),(25,13),(21,20),(32,22),(28,22),(35,23),(29,23),(27,26),(36,30),(33,30),(42,30),(37,31),(34,31),(43,31),(39,38),(50,40),(46,40),(53,41),(47,41),(45,44),(54,48),(51,48),(60,48),(55,49),(52,49),(61,49),(57,56),(68,58),(64,58),(77,58),(71,59),(65,59),(74,59),(63,62),(78,66),(69,66),(84,66),(79,67),(70,67),(85,67),(90,72),(75,72),(96,72),(91,73),(76,73),(97,73),(81,80),(94,82),(88,82),(100,82),(95,83),(89,83),(101,83),(87,86),(99,98)]

def reps : List Nat := [0,1,2,3,4,5,6,9,12,13,20,22,23,26,30,31,38,40,41,44,48,49,56,58,59,62,66,67,72,73,80,82,83,86,92,93,98]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem firstCover : coversBy (List.range 102) reps initial = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem pin {v f : Nat → Nat} (hv : ∀ i, i < 102 → f (v i) / 2 = orig i)
    (hb : impossibleColoring v) : agrees v initial := by
  have e14 : v 14 = v 0 := by
    have h := forcePair hv hb (571902829842432 + 211114956980745 * 4503599627370496) 0 [(0,14)] (by decide +kernel)
    simp only [clash, or_false] at h
    exact h.symm
  have e7 : v 7 = v 1 := by
    have h := forcePair hv hb (571902847036396 + 536082574294777 * 4503599627370496) 1040 [(1,7)] (by decide +kernel)
    simp only [clash, or_false] at h
    exact h.symm
  have e10 : v 10 = v 4 := by
    have h := forcePair hv hb (571902847033944 + 536082574294777 * 4503599627370496) 130 [(10,4)] (by decide +kernel)
    simp only [clash, or_false] at h
    exact h
  have e11 : v 11 = v 2 := by
    have h := forcePair hv hb (571902847037146 + 536082574294777 * 4503599627370496) 288 [(2,11)] (by decide +kernel)
    simp only [clash, or_false] at h
    exact h.symm
  have e8 : v 8 = v 5 := by
    have h := forcePair hv hb (571902847033960 + 536082574294777 * 4503599627370496) 2052 [(8,5)] (by decide +kernel)
    simp only [clash, or_false] at h
    exact h
  have e17 : v 17 = v 3 := by
    have h := forcePair hv hb (571902847033344 + 35738547355385 * 4503599627370496) (576 + 3298534883328 * 4503599627370496) [(3,17)] (by decide +kernel)
    simp only [clash, or_false] at h
    exact h.symm
  have e18 : v 18 = v 12 := by
    have h := forcePair hv hb (571902813011968 + 211114956980745 * 4503599627370496) 16809984 [(12,18)] (by decide +kernel)
    simp only [clash, or_false] at h
    exact h.symm
  have e15 : v 15 = v 12 := by
    have h := forcePair hv hb (567466094338048 + 211114956980745 * 4503599627370496) 16777216 [(12,15),(18,15)] (by decide +kernel)
    simp only [clash, or_false, or_self, e18] at h
    exact h.symm
  have e24 : v 24 = v 12 := by
    have h := forcePair hv hb (567466076930048 + 211114956980745 * 4503599627370496) 0 [(12,24),(15,24),(18,24)] (by decide +kernel)
    simp only [clash, or_false, or_self, e15, e18] at h
    exact h.symm
  have e19 : v 19 = v 13 := by
    have h := forcePair hv hb (567466077237248 + 211114956980745 * 4503599627370496) 33619968 [(19,13)] (by decide +kernel)
    simp only [clash, or_false] at h
    exact h
  have e16 : v 16 = v 13 := by
    have h := forcePair hv hb (571902813282304 + 211114956980745 * 4503599627370496) 33554432 [(16,13),(16,19)] (by decide +kernel)
    simp only [clash, or_false, or_self, e19] at h
    exact h
  have e25 : v 25 = v 13 := by
    have h := forcePair hv hb (567466093707264 + 211114956980745 * 4503599627370496) 0 [(13,25),(16,25),(19,25)] (by decide +kernel)
    simp only [clash, or_false, or_self, e16, e19] at h
    exact h.symm
  have e21 : v 21 = v 20 := by
    have h := forcePair hv hb (571902813798400 + 211114956980745 * 4503599627370496) 0 [(21,20)] (by decide +kernel)
    simp only [clash, or_false] at h
    exact h
  have e32 : v 32 = v 22 := by
    have h := forcePair hv hb (571902820089856 + 211114956980745 * 4503599627370496) 268435456 [(32,22)] (by decide +kernel)
    simp only [clash, or_false] at h
    exact h
  have e28 : v 28 = v 22 := by
    have h := forcePair hv hb (567465590390784 + 211114956980745 * 4503599627370496) 0 [(28,22),(28,32)] (by decide +kernel)
    simp only [clash, or_false, or_self, e32] at h
    exact h
  have e35 : v 35 = v 23 := by
    have h := forcePair hv hb (571902824284160 + 211114956980745 * 4503599627370496) 536870912 [(35,23)] (by decide +kernel)
    simp only [clash, or_false] at h
    exact h
  have e29 : v 29 = v 23 := by
    have h := forcePair hv hb (567465321955328 + 211114956980745 * 4503599627370496) 0 [(29,23),(29,35)] (by decide +kernel)
    simp only [clash, or_false, or_self, e35] at h
    exact h
  have e27 : v 27 = v 26 := by
    have h := forcePair hv hb (567465993043968 + 211114956980745 * 4503599627370496) 0 [(26,27)] (by decide +kernel)
    simp only [clash, or_false] at h
    exact h.symm
  have e36 : v 36 = v 30 := by
    have h := forcePair hv hb (563053581041664 + 211114956980745 * 4503599627370496) 4406636445696 [(30,36)] (by decide +kernel)
    simp only [clash, or_false] at h
    exact h.symm
  have e33 : v 33 = v 30 := by
    have h := forcePair hv hb (3936177013915648 + 211114956980486 * 4503599627370496) 4398046511104 [(30,33),(36,33)] (by decide +kernel)
    simp only [clash, or_false, or_self, e36] at h
    exact h.symm
  have e42 : v 42 = v 30 := by
    have h := forcePair hv hb (3931613611163648 + 211114956980486 * 4503599627370496) 0 [(30,42),(33,42),(36,42)] (by decide +kernel)
    simp only [clash, or_false, or_self, e33, e36] at h
    exact h.symm
  have e37 : v 37 = v 31 := by
    have h := forcePair hv hb (563091963117568 + 211114956980745 * 4503599627370496) 8813272891392 [(31,37)] (by decide +kernel)
    simp only [clash, or_false] at h
    exact h.symm
  have e34 : v 34 = v 31 := by
    have h := forcePair hv hb (563124448002048 + 211114956980745 * 4503599627370496) 8796093022208 [(34,31),(34,37)] (by decide +kernel)
    simp only [clash, or_false, or_self, e37] at h
    exact h
  have e43 : v 43 = v 31 := by
    have h := forcePair hv hb (3936011657674752 + 211114956980486 * 4503599627370496) 0 [(31,43),(34,43),(37,43)] (by decide +kernel)
    simp only [clash, or_false, or_self, e34, e37] at h
    exact h.symm
  have e39 : v 39 = v 38 := by
    have h := forcePair hv hb (563259739471872 + 211114956980745 * 4503599627370496) 0 [(39,38)] (by decide +kernel)
    simp only [clash, or_false] at h
    exact h
  have e50 : v 50 = v 40 := by
    have h := forcePair hv hb (564909006913536 + 211114956980745 * 4503599627370496) 70368744177664 [(50,40)] (by decide +kernel)
    simp only [clash, or_false] at h
    exact h
  have e46 : v 46 = v 40 := by
    have h := forcePair hv hb (3804070262341632 + 211114956980486 * 4503599627370496) 0 [(46,40),(46,50)] (by decide +kernel)
    simp only [clash, or_false, or_self, e50] at h
    exact h
  have e53 : v 53 = v 41 := by
    have h := forcePair hv hb (566008518541312 + 211114956980745 * 4503599627370496) 140737488355328 [(53,41)] (by decide +kernel)
    simp only [clash, or_false] at h
    exact h
  have e47 : v 47 = v 41 := by
    have h := forcePair hv hb (3733701518163968 + 211114956980486 * 4503599627370496) 0 [(47,41),(47,53)] (by decide +kernel)
    simp only [clash, or_false, or_self, e53] at h
    exact h
  have e45 : v 45 = v 44 := by
    have h := forcePair hv hb (3909623378608128 + 211114956980486 * 4503599627370496) 0 [(44,45)] (by decide +kernel)
    simp only [clash, or_false] at h
    exact h.symm
  have e54 : v 54 = v 48 := by
    have h := forcePair hv hb (143796053475328 + 211114956980230 * 4503599627370496) (2251799813685248 + 256 * 4503599627370496) [(48,54)] (by decide +kernel)
    simp only [clash, or_false] at h
    exact h.symm
  have e51 : v 51 = v 48 := by
    have h := forcePair hv hb (2958545820581888 + 607620623318779 * 4503599627370496) (0 + 256 * 4503599627370496) [(48,51),(54,51)] (by decide +kernel)
    simp only [clash, or_false, or_self, e54] at h
    exact h.symm
  have e60 : v 60 = v 48 := by
    have h := forcePair hv hb (143796053475328 + 607620623318514 * 4503599627370496) 0 [(48,60),(51,60),(54,60)] (by decide +kernel)
    simp only [clash, or_false, or_self, e51, e54] at h
    exact h.symm
  have e55 : v 55 = v 49 := by
    have h := forcePair hv hb (1198227704512512 + 211114956980232 * 4503599627370496) (0 + 513 * 4503599627370496) [(49,55)] (by decide +kernel)
    simp only [clash, or_false] at h
    exact h.symm
  have e52 : v 52 = v 49 := by
    have h := forcePair hv hb (706746006896640 + 211114956980234 * 4503599627370496) (0 + 512 * 4503599627370496) [(52,49),(52,55)] (by decide +kernel)
    simp only [clash, or_false, or_self, e55] at h
    exact h
  have e61 : v 61 = v 49 := by
    have h := forcePair hv hb (143796053475328 + 607620623318770 * 4503599627370496) 0 [(49,61),(52,61),(55,61)] (by decide +kernel)
    simp only [clash, or_false, or_self, e52, e55] at h
    exact h.symm
  have e57 : v 57 = v 56 := by
    have h := forcePair hv hb (143796053475328 + 211114956980242 * 4503599627370496) 0 [(57,56)] (by decide +kernel)
    simp only [clash, or_false] at h
    exact h
  have e68 : v 68 = v 58 := by
    have h := forcePair hv hb (143796053475328 + 211114956980338 * 4503599627370496) (0 + 33558528 * 4503599627370496) [(68,58)] (by decide +kernel)
    simp only [clash, or_false] at h
    exact h
  have e64 : v 64 = v 58 := by
    have h := forcePair hv hb (3240020797292544 + 211114956988175 * 4503599627370496) (0 + 33554432 * 4503599627370496) [(58,64),(68,64)] (by decide +kernel)
    simp only [clash, or_false, or_self, e68] at h
    exact h.symm
  have e77 : v 77 = v 58 := by
    have h := forcePair hv hb (143796053475328 + 589753511645298 * 4503599627370496) 0 [(77,58),(77,64),(77,68)] (by decide +kernel)
    simp only [clash, or_false, or_self, e64, e68] at h
    exact h
  have e71 : v 71 = v 59 := by
    have h := forcePair hv hb (143796053475328 + 211114956980402 * 4503599627370496) (0 + 4202496 * 4503599627370496) [(71,59)] (by decide +kernel)
    simp only [clash, or_false] at h
    exact h
  have e65 : v 65 = v 59 := by
    have h := forcePair hv hb (3240020797292544 + 211114956992271 * 4503599627370496) (0 + 4194304 * 4503599627370496) [(59,65),(71,65)] (by decide +kernel)
    simp only [clash, or_false, or_self, e71] at h
    exact h.symm
  have e74 : v 74 = v 59 := by
    have h := forcePair hv hb (143796053475328 + 589753512108210 * 4503599627370496) 0 [(74,59),(74,65),(74,71)] (by decide +kernel)
    simp only [clash, or_false, or_self, e65, e71] at h
    exact h
  have e63 : v 63 = v 62 := by
    have h := forcePair hv hb (143796053475328 + 607620623317234 * 4503599627370496) 0 [(62,63)] (by decide +kernel)
    simp only [clash, or_false] at h
    exact h.symm
  have e78 : v 78 = v 66 := by
    have h := forcePair hv hb (143796053475328 + 211106304368818 * 4503599627370496) (0 + 4295098368 * 4503599627370496) [(66,78)] (by decide +kernel)
    simp only [clash, or_false] at h
    exact h.symm
  have e69 : v 69 = v 66 := by
    have h := forcePair hv hb (143796053475328 + 1068995756073138 * 4503599627370496) (0 + 4294967296 * 4503599627370496) [(66,69),(78,69)] (by decide +kernel)
    simp only [clash, or_false, or_self, e78] at h
    exact h.symm
  have e84 : v 84 = v 66 := by
    have h := forcePair hv hb (143796053475328 + 1068991326462130 * 4503599627370496) 0 [(66,84),(69,84),(78,84)] (by decide +kernel)
    simp only [clash, or_false, or_self, e69, e78] at h
    exact h.symm
  have e79 : v 79 = v 67 := by
    have h := forcePair hv hb (143796053475328 + 211106400374898 * 4503599627370496) (0 + 8590196736 * 4503599627370496) [(67,79)] (by decide +kernel)
    simp only [clash, or_false] at h
    exact h.symm
  have e70 : v 70 = v 67 := by
    have h := forcePair hv hb (143796053475328 + 211106371510450 * 4503599627370496) (0 + 8589934592 * 4503599627370496) [(70,67),(70,79)] (by decide +kernel)
    simp only [clash, or_false, or_self, e79] at h
    exact h
  have e85 : v 85 = v 67 := by
    have h := forcePair hv hb (143796053475328 + 1068995621429426 * 4503599627370496) 0 [(67,85),(70,85),(79,85)] (by decide +kernel)
    simp only [clash, or_false, or_self, e70, e79] at h
    exact h.symm
  have e90 : v 90 = v 72 := by
    have h := forcePair hv hb (143796053475328 + 607620619636850 * 4503599627370496) (0 + 17592194433024 * 4503599627370496) [(90,72)] (by decide +kernel)
    simp only [clash, or_false] at h
    exact h
  have e75 : v 75 = v 72 := by
    have h := forcePair hv hb (143796053475328 + 607620598079666 * 4503599627370496) (0 + 17592186044416 * 4503599627370496) [(72,75),(90,75)] (by decide +kernel)
    simp only [clash, or_false, or_self, e90] at h
    exact h.symm
  have e96 : v 96 = v 72 := by
    have h := forcePair hv hb (143796053475328 + 589478628958386 * 4503599627370496) 0 [(72,96),(75,96),(90,96)] (by decide +kernel)
    simp only [clash, or_false, or_self, e75, e90] at h
    exact h.symm
  have e91 : v 91 = v 73 := by
    have h := forcePair hv hb (143796053475328 + 589753518399666 * 4503599627370496) (0 + 35184388866048 * 4503599627370496) [(91,73)] (by decide +kernel)
    simp only [clash, or_false] at h
    exact h
  have e76 : v 76 = v 73 := by
    have h := forcePair hv hb (143796053475328 + 589753561976946 * 4503599627370496) (0 + 35184372088832 * 4503599627370496) [(73,76),(91,76)] (by decide +kernel)
    simp only [clash, or_false, or_self, e91] at h
    exact h.symm
  have e97 : v 97 = v 73 := by
    have h := forcePair hv hb (143796053475328 + 607070815002802 * 4503599627370496) 0 [(73,97),(76,97),(91,97)] (by decide +kernel)
    simp only [clash, or_false, or_self, e76, e91] at h
    exact h.symm
  have e81 : v 81 = v 80 := by
    have h := forcePair hv hb (143796053475328 + 211106505695410 * 4503599627370496) 0 [(81,80)] (by decide +kernel)
    simp only [clash, or_false] at h
    exact h
  have e94 : v 94 = v 82 := by
    have h := forcePair hv hb (143796053475328 + 211108116308146 * 4503599627370496) (0 + 281543696187392 * 4503599627370496) [(94,82)] (by decide +kernel)
    simp only [clash, or_false] at h
    exact h
  have e88 : v 88 = v 82 := by
    have h := forcePair hv hb (143796053475328 + 211239583015090 * 4503599627370496) (0 + 281474976710656 * 4503599627370496) [(82,88),(94,88)] (by decide +kernel)
    simp only [clash, or_false, or_self, e94] at h
    exact h.symm
  have e100 : v 100 = v 82 := by
    have h := forcePair hv hb (143796053475328 + 1064467652157618 * 4503599627370496) 0 [(82,100),(88,100),(94,100)] (by decide +kernel)
    simp only [clash, or_false, or_self, e88, e94] at h
    exact h.symm
  have e95 : v 95 = v 83 := by
    have h := forcePair hv hb (143796053475328 + 505909773000882 * 4503599627370496) (0 + 563087392374784 * 4503599627370496) [(83,95)] (by decide +kernel)
    simp only [clash, or_false] at h
    exact h.symm
  have e89 : v 89 = v 83 := by
    have h := forcePair hv hb (143796053475328 + 505848099512498 * 4503599627370496) (0 + 562949953421312 * 4503599627370496) [(89,83),(89,95)] (by decide +kernel)
    simp only [clash, or_false, or_self, e95] at h
    exact h
  have e101 : v 101 = v 83 := by
    have h := forcePair hv hb (143796053475328 + 220042722025650 * 4503599627370496) 0 [(101,83),(101,89),(101,95)] (by decide +kernel)
    simp only [clash, or_false, or_self, e89, e95] at h
    exact h
  have e87 : v 87 = v 86 := by
    have h := forcePair hv hb (143796053475328 + 1068969851625650 * 4503599627370496) 0 [(86,87)] (by decide +kernel)
    simp only [clash, or_false] at h
    exact h.symm
  have e99 : v 99 = v 98 := by
    have h := forcePair hv hb (143796053475328 + 642255187091634 * 4503599627370496) 0 [(99,98)] (by decide +kernel)
    simp only [clash, or_false] at h
    exact h
  exact ⟨e14, e7, e10, e11, e8, e17, e18, e15, e24, e19, e16, e25, e21, e32, e28, e35, e29, e27, e36, e33, e42, e37, e34, e43, e39, e50, e46, e53, e47, e45, e54, e51, e60, e55, e52, e61, e57, e68, e64, e77, e71, e65, e74, e63, e78, e69, e84, e79, e70, e85, e90, e75, e96, e91, e76, e97, e81, e94, e88, e100, e95, e89, e101, e87, e99, True.intro⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem lastPairs {v f : Nat → Nat} (hv : ∀ i, i < 102 → f (v i) / 2 = orig i)
    (hb : impossibleColoring v) (ha : agrees v initial) :
    v 9 = v 6 ∧ v 93 = v 92 ∧
    ((v 4 = v 1 ∧ v 5 = v 2) ∨ (v 4 = v 1 ∧ v 6 = v 3) ∨ (v 5 = v 2 ∧ v 6 = v 3)) := by
  have e7 : v 7 = v 1 := agreeMem (e := (7,1)) ha (by decide +kernel)
  have e10 : v 10 = v 4 := agreeMem (e := (10,4)) ha (by decide +kernel)
  have e11 : v 11 = v 2 := agreeMem (e := (11,2)) ha (by decide +kernel)
  have e8 : v 8 = v 5 := agreeMem (e := (8,5)) ha (by decide +kernel)
  have e17 : v 17 = v 3 := agreeMem (e := (17,3)) ha (by decide +kernel)
  have h0 := forcePair hv hb (571902847036204 + 536082574294777 * 4503599627370496) 0 [(6,3),(6,9),(6,17),(6,92),(6,93)] (by decide +kernel)
  have h1 := forcePair hv hb (571902847034586 + 211114956980745 * 4503599627370496) 0 [(9,3),(9,6),(9,17),(92,3),(92,6),(92,17),(93,3),(93,6),(93,17)] (by decide +kernel)
  have h2 := forcePair hv hb (571902847034586 + 536082574294777 * 4503599627370496) 0 [(9,3),(9,6),(9,17),(9,92),(9,93)] (by decide +kernel)
  have h3 := forcePair hv hb (571902847036204 + 211114956980745 * 4503599627370496) 0 [(6,3),(6,9),(6,17),(92,3),(92,9),(92,17),(93,3),(93,9),(93,17)] (by decide +kernel)
  have h4 := forcePair hv hb (143796053475328 + 626587174707378 * 4503599627370496) 0 [(3,92),(6,92),(9,92),(17,92),(93,92)] (by decide +kernel)
  have h5 := forcePair hv hb (143796053475904 + 499248882262194 * 4503599627370496) 0 [(3,6),(3,9),(3,93),(17,6),(17,9),(17,93),(92,6),(92,9),(92,93)] (by decide +kernel)
  have h6 := forcePair hv hb (143796053475392 + 626587174707378 * 4503599627370496) 0 [(3,6),(3,92),(9,6),(9,92),(17,6),(17,92),(93,6),(93,92)] (by decide +kernel)
  have h7 := forcePair hv hb (143796053475840 + 499248882262194 * 4503599627370496) 0 [(3,9),(3,93),(6,9),(6,93),(17,9),(17,93),(92,9),(92,93)] (by decide +kernel)
  have h8 := forcePair hv hb (143796053475840 + 626587174707378 * 4503599627370496) 0 [(3,9),(3,92),(6,9),(6,92),(17,9),(17,92),(93,9),(93,92)] (by decide +kernel)
  have h9 := forcePair hv hb (143796053475392 + 499248882262194 * 4503599627370496) 0 [(3,6),(3,93),(9,6),(9,93),(17,6),(17,93),(92,6),(92,93)] (by decide +kernel)
  have h10 := forcePair hv hb (143796053475904 + 626587174707378 * 4503599627370496) 0 [(3,6),(3,9),(3,92),(17,6),(17,9),(17,92),(93,6),(93,9),(93,92)] (by decide +kernel)
  have h11 := forcePair hv hb (143796053475328 + 499248882262194 * 4503599627370496) 0 [(3,93),(6,93),(9,93),(17,93),(92,93)] (by decide +kernel)
  have h12 := forcePair hv hb (571902847037020 + 536082574294777 * 4503599627370496) 0 [(1,4),(1,10),(7,4),(7,10),(5,2),(5,11),(8,2),(8,11)] (by decide +kernel)
  have h13 := forcePair hv hb (571902847034392 + 211114956980745 * 4503599627370496) 0 [(1,4),(1,10),(7,4),(7,10),(6,3),(6,17),(9,3),(9,17),(92,3),(92,17),(93,3),(93,17)] (by decide +kernel)
  have h14 := forcePair hv hb (571902847034392 + 536082574294777 * 4503599627370496) 0 [(1,4),(1,10),(7,4),(7,10),(6,3),(6,17),(6,92),(6,93),(9,3),(9,17),(9,92),(9,93)] (by decide +kernel)
  have h15 := forcePair hv hb (571902847033640 + 211114956980745 * 4503599627370496) 0 [(2,5),(2,8),(11,5),(11,8),(6,3),(6,17),(9,3),(9,17),(92,3),(92,17),(93,3),(93,17)] (by decide +kernel)
  have h16 := forcePair hv hb (571902847033640 + 536082574294777 * 4503599627370496) 0 [(2,5),(2,8),(11,5),(11,8),(6,3),(6,17),(6,92),(6,93),(9,3),(9,17),(9,92),(9,93)] (by decide +kernel)
  simp only [clash, or_false, or_self, e7, e10, e11, e8, e17] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  clear hv hb ha
  grind (splits := 32) only

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem noRoom {v f : Nat → Nat} (hv : ∀ i, i < 102 → f (v i) / 2 = orig i)
    (hs : ∀ w, w < 34 → ∃ i, i < 102 ∧ v i = w) (hb : impossibleColoring v) : False := by
  have ha := pin hv hb
  have sub : List.range 34 ⊆ reps.map v := by
    intro w hw
    obtain ⟨i,hi,he⟩ := hs w (List.mem_range.mp hw)
    exact shrink firstCover ha (List.mem_map.mpr ⟨i, List.mem_range.mpr hi, he⟩)
  have small (r : List Nat) (es : List (Nat × Nat)) (h : agrees v es)
      (hc : coversBy reps r es = true) (hl : r.length = 33) : False := by
    have incl : List.range 34 ⊆ r.map v := fun _ hw => shrink hc h (sub hw)
    have size := List.nodup_range.length_le_of_subset incl
    rw [List.length_range, List.length_map, hl] at size
    omega
  obtain ⟨a,b,h⟩ := lastPairs hv hb ha
  rcases h with ⟨c,d⟩ | ⟨c,d⟩ | ⟨c,d⟩
  · exact small [0,1,2,3,6,12,13,20,22,23,26,30,31,38,40,41,44,48,49,56,58,59,62,66,67,72,73,80,82,83,86,92,98]
      [(9,6),(93,92),(4,1),(5,2)] ⟨a, b, c, d, True.intro⟩ (by decide +kernel) rfl
  · exact small [0,1,2,3,5,12,13,20,22,23,26,30,31,38,40,41,44,48,49,56,58,59,62,66,67,72,73,80,82,83,86,92,98]
      [(9,3),(93,92),(4,1),(6,3)] ⟨a.trans d, b, c, d, True.intro⟩ (by decide +kernel) rfl
  · exact small [0,1,2,3,4,12,13,20,22,23,26,30,31,38,40,41,44,48,49,56,58,59,62,66,67,72,73,80,82,83,86,92,98]
      [(9,3),(93,92),(5,2),(6,3)] ⟨a.trans d, b, c, d, True.intro⟩ (by decide +kernel) rfl

end PEqualNP.Outside.L_lib_25897_aux

open PEqualNP.Outside.L_lib_25897_aux

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
theorem PEqualNP.Outside.L_lib_25897 : ¬ (∀ (Cl : List (List ℕ)),
  Cl = [[1, 2, 4], [7, 2, 4], [7, 2, 5], [6, 2, 5], [9, 10, 0], [8, 11, 6], [8, 10, 12], [13, 14, 16], [9, 11, 18], [19, 14, 16], [21, 22, 14], [20, 23, 17], [20, 22, 24], [25, 26, 28], [21, 23, 30], [31, 26, 28], [33, 34, 26], [32, 35, 29], [32, 34, 36], [37, 38, 40], [33, 35, 42], [43, 38, 40], [45, 46, 38], [44, 47, 41], [49, 50, 41], [48, 51, 38], [44, 46, 52], [53, 54, 56], [45, 47, 58], [59, 54, 56], [48, 50, 7], [6, 55, 56], [48, 50, 60], [61, 54, 57]] →
  let naeL : List (List ℕ) → (ℕ → Bool) → ℕ → Prop := fun F A c =>
    ∃ p : ℕ, p < (F.getD c []).length ∧ ∃ q : ℕ, q < (F.getD c []).length ∧
      (A ((F.getD c []).getD p 0 / 2) != ((F.getD c []).getD p 0 % 2 == 1)) ≠
      (A ((F.getD c []).getD q 0 / 2) != ((F.getD c []).getD q 0 % 2 == 1))
  let bad : List (List ℕ) → Prop := fun F => ¬ ∃ A : ℕ → Bool, ∀ c : ℕ, c < F.length → naeL F A c
  let minl : List (List ℕ) → Prop := fun F =>
    ∀ c : ℕ, c < F.length → ∃ A : ℕ → Bool, ∀ d : ℕ, d < F.length → d ≠ c → naeL F A d
  let img : (ℕ → ℕ) → ℕ → ℕ := fun f l => 2 * (f (l / 2) / 2) + (f (l / 2) % 2 + l % 2) % 2
  let onto : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f =>
    ∀ c : ℕ, c < Cp.length → ∃ d : ℕ, d < F.length ∧ (Cp.getD c []).map (img f) = F.getD d []
  let sq : List (List ℕ) → Prop := fun F =>
    (∀ c : ℕ, c < F.length → ∀ p : ℕ, p < (F.getD c []).length → (F.getD c []).getD p 0 / 2 < F.length) ∧
    (∀ v : ℕ, v < F.length → ∃ c : ℕ, c < F.length ∧ ∃ p : ℕ, p < (F.getD c []).length ∧ (F.getD c []).getD p 0 / 2 = v)
  let fold : List (List ℕ) → List (List ℕ) → (ℕ → ℕ) → Prop := fun Cp F f => sq Cp ∧ bad Cp ∧ minl Cp ∧ onto Cp F f
  ∃ (Cp : List (List ℕ)) (f : ℕ → ℕ), fold Cp Cl f ∧ Cp.length ≤ 34) := by
  intro h
  obtain ⟨C, f, ⟨sq, bad, _, onto⟩, hn⟩ := h rows rfl
  obtain ⟨v, hv, hs, hb⟩ := toPositions C f hn sq.2 bad onto
  exact noRoom hv hs hb
