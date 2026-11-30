import PEqualNP.Defs
import PEqualNP.Library.LRAT.LinkN2

namespace PEqualNP.Outside.V_meta_106004__k10.Helpers

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Library.LRAT
  PEqualNP.Library.LRAT.LinkN

def f_0 (x : Fin 7 → Bool) : Bool := (340282366920938369034491658928201400320 : ℕ).testBit (tableIndex x)
def f_1 (x : Fin 6 → Bool) : Bool := (18446743665679269888 : ℕ).testBit (tableIndex x)
def f_2 (x : Fin 5 → Bool) : Bool := (4294768640 : ℕ).testBit (tableIndex x)
def f_3 (x : Fin 4 → Bool) : Bool := (65216 : ℕ).testBit (tableIndex x)
def f_4 (x : Fin 4 → Bool) : Bool := (65248 : ℕ).testBit (tableIndex x)
def f_5 (x : Fin 6 → Bool) : Bool := (18446743940561371136 : ℕ).testBit (tableIndex x)

def witness : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [5, 8]⟩, ⟨.and, [3, 2]⟩, ⟨.and, [9, 6]⟩, ⟨.and, [10, 7]⟩, ⟨.or, [12, 4]⟩, ⟨.or, [11, 13]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [14, 15]⟩], 16⟩

def okOp (g : Gate) : Bool :=
  match g.op with
  | .and | .or | .not => true
  | _ => false

theorem okOpSound (g : Gate) (ok : okOp g = true) : g.op = .and ∨ g.op = .or ∨ g.op = .not := by
  cases h : g.op <;> simp [okOp, h] at ok ⊢

theorem witnessFit : FanInTwo witness := by
  have legal : witness.gates.all (fun g => okOp g && decide (g.inputs.length ≤ 2)) = true := by
    decide +kernel
  intro g hg
  have passed := List.all_eq_true.mp legal g hg
  simp only [Bool.and_eq_true, decide_eq_true_eq] at passed
  exact ⟨by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using okOpSound g passed.1, passed.2⟩

theorem upperHalf : HasCircuitSize 7 f_0 10 :=
  ⟨witness, witnessFit, by decide, by decide +kernel⟩

abbrev WVal := Bool ⊕ ℕ

def evalWVal (w : List Bool) : WVal → Bool
  | .inl b => b
  | .inr idx => w.getD idx false

def extractWires : List WVal → List ℕ
  | [] => []
  | .inr idx :: rest => idx :: extractWires rest
  | .inl _ :: rest => extractWires rest

def hasConst (b : Bool) : List WVal → Bool
  | [] => false
  | .inl c :: rest => (c == b) || hasConst b rest
  | .inr _ :: rest => hasConst b rest

def usedInputs (g : Gate) : List ℕ :=
  match g.op with
  | .not => g.inputs.take 1
  | _ => g.inputs

def stepGate (n : ℕ) (acc : List Gate × List WVal) (g : Gate) : List Gate × List WVal :=
  let gs' := acc.1
  let m := acc.2
  let vs := g.inputs.map (fun u => m.getD u (.inl false))
  match g.op with
  | .not =>
    match vs.headD (.inl false) with
    | .inl b => (gs', m ++ [.inl (!b)])
    | .inr idx => (gs' ++ [⟨.not, [idx]⟩], m ++ [.inr (n + gs'.length)])
  | .and =>
    if hasConst false vs then (gs', m ++ [.inl false])
    else
      match extractWires vs with
      | [] => (gs', m ++ [.inl true])
      | [idx] => (gs', m ++ [.inr idx])
      | ws => (gs' ++ [⟨.and, ws⟩], m ++ [.inr (n + gs'.length)])
  | .or =>
    if hasConst true vs then (gs', m ++ [.inl true])
    else
      match extractWires vs with
      | [] => (gs', m ++ [.inl false])
      | [idx] => (gs', m ++ [.inr idx])
      | ws => (gs' ++ [⟨.or, ws⟩], m ++ [.inr (n + gs'.length)])
  | _ => (gs', m ++ [.inl false])

def initMap (n i : ℕ) (c : Bool) : List WVal :=
  (List.range (n + 1)).map fun k =>
    if k == i then .inl c else if k < i then .inr k else .inr (k - 1)

def insertBit {n : ℕ} (i : Fin (n + 1)) (c : Bool) (x : Fin n → Bool) : Fin (n + 1) → Bool :=
  fun k =>
    if h1 : k.val = i.val then c
    else if h2 : k.val < i.val then x ⟨k.val, by omega⟩
    else x ⟨k.val - 1, by omega⟩

theorem extractWires_length_le (vs : List WVal) : (extractWires vs).length ≤ vs.length := by
  induction vs with
  | nil => simp [extractWires]
  | cons v rest ih =>
    cases v <;> simp only [extractWires, List.length_cons] <;> omega

theorem extractWires_mem {vs : List WVal} {a : ℕ} (h : a ∈ extractWires vs) :
    .inr a ∈ vs := by
  induction vs with
  | nil => simp [extractWires] at h
  | cons v r ih =>
    cases v with
    | inl _ => simp only [extractWires] at h; exact List.mem_cons_of_mem _ (ih h)
    | inr idx =>
      simp only [extractWires, List.mem_cons] at h
      rcases h with rfl | hr
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hr)

theorem extractWires_length_lt_of_const {vs : List WVal} {b : Bool} (hmem : .inl b ∈ vs) :
    (extractWires vs).length < vs.length := by
  induction vs with
  | nil => simp at hmem
  | cons v r ih =>
    rcases List.mem_cons.1 hmem with rfl | hr
    · simp only [extractWires, List.length_cons]
      have := extractWires_length_le r; omega
    · cases v <;> simp only [extractWires, List.length_cons] <;> have := ih hr <;> omega

theorem hasConst_false_and (w : List Bool) (vs : List WVal) :
    hasConst false vs = true → (vs.map (evalWVal w)).all id = false := by
  induction vs with
  | nil => intro h; simp [hasConst] at h
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | false => intro _; simp [evalWVal]
      | true =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.all_cons, evalWVal, id_eq, Bool.true_and]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.all_cons, id_eq, ih h, Bool.and_false]

theorem extractWires_and (w : List Bool) (vs : List WVal) :
    hasConst false vs = false →
    (vs.map (evalWVal w)).all id = ((extractWires vs).map fun idx => w.getD idx false).all id := by
  induction vs with
  | nil => intro _; rfl
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | false => intro h; simp [hasConst] at h
      | true =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.all_cons, evalWVal, id_eq, Bool.true_and, extractWires]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.all_cons, evalWVal, id_eq, extractWires, ih h]

theorem hasConst_true_or (w : List Bool) (vs : List WVal) :
    hasConst true vs = true → (vs.map (evalWVal w)).any id = true := by
  induction vs with
  | nil => intro h; simp [hasConst] at h
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | true => intro _; simp [evalWVal]
      | false =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.any_cons, evalWVal, id_eq, Bool.false_or]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.any_cons, id_eq, ih h, Bool.or_true]

theorem extractWires_or (w : List Bool) (vs : List WVal) :
    hasConst true vs = false →
    (vs.map (evalWVal w)).any id = ((extractWires vs).map fun idx => w.getD idx false).any id := by
  induction vs with
  | nil => intro _; rfl
  | cons v rest ih =>
    cases v with
    | inl b =>
      cases b with
      | true => intro h; simp [hasConst] at h
      | false =>
        intro h
        simp only [hasConst] at h
        simp only [List.map_cons, List.any_cons, evalWVal, id_eq, Bool.false_or, extractWires]
        exact ih h
    | inr idx =>
      intro h
      simp only [hasConst] at h
      simp only [List.map_cons, List.any_cons, evalWVal, id_eq, extractWires, ih h]

theorem list_getD_append_right {α : Type} (l : List α) (a d : α) (k : ℕ) :
    (l ++ [a]).getD k d = if k < l.length then l.getD k d else if k = l.length then a else d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]
  split_ifs with h1 h2
  · rfl
  · subst h2; simp
  · have hge : 1 ≤ k - l.length := by omega
    rw [List.getElem?_eq_none (by simp; omega)]
    rfl

theorem getD_of_lt_append {α : Type} (l : List α) (a d : α) (k : ℕ) (hk : k < l.length) :
    (l ++ [a]).getD k d = l.getD k d := by
  rw [list_getD_append_right]
  simp [hk]

theorem evalWVal_append (w : List Bool) (b : Bool) (v : WVal)
    (h : match v with | .inl _ => True | .inr idx => idx < w.length) :
    evalWVal (w ++ [b]) v = evalWVal w v := by
  cases v with
  | inl c => rfl
  | inr idx => exact getD_of_lt_append w b false idx h

def ValidMap (bound : ℕ) (m : List WVal) : Prop :=
  ∀ v ∈ m, match v with | .inl _ => True | .inr idx => idx < bound

def ValidGateOp (g : Gate) : Prop :=
  g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

def SimInv (n : ℕ) (x : List Bool) (w : List Bool) (gs' : List Gate) (m : List WVal) : Prop :=
  (∀ g' ∈ gs', ValidGateOp g') ∧
  w.length = m.length ∧
  ValidMap (n + gs'.length) m ∧
  (∀ k, w.getD k false = evalWVal (Circuit.wires ⟨gs', 0⟩ x) (m.getD k (.inl false)))

theorem wires_length (gs : List Gate) (x : List Bool) :
    (Circuit.wires ⟨gs, 0⟩ x).length = x.length + gs.length := by
  unfold Circuit.wires
  dsimp
  induction gs using List.reverseRecOn with
  | nil => simp
  | append_singleton gs g ih =>
    rw [List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil, List.length_append, List.length_singleton, ih]
    omega

theorem wires_append_singleton (gs : List Gate) (g : Gate) (x : List Bool) :
    Circuit.wires ⟨gs ++ [g], 0⟩ x =
      let w := Circuit.wires ⟨gs, 0⟩ x
      w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)] := by
  unfold Circuit.wires
  simp [List.foldl_append]

theorem validMap_mono {b1 b2 : ℕ} {m : List WVal} (hle : b1 ≤ b2) (h : ValidMap b1 m) : ValidMap b2 m := by
  intro v hv
  have := h v hv
  cases v with
  | inl _ => trivial
  | inr idx => omega

theorem getD_mem_or_const (m : List WVal) (k : ℕ) :
    m.getD k (.inl false) ∈ m ∨ m.getD k (.inl false) = .inl false := by
  by_cases hk : k < m.length
  · left
    rw [List.getD_eq_getElem _ _ hk]
    exact List.getElem_mem hk
  · right
    rw [List.getD_eq_default _ _ (by omega)]

theorem evalWVal_map_inputs (w w' : List Bool) (m : List WVal) (ins : List ℕ)
    (heq : ∀ k, w.getD k false = evalWVal w' (m.getD k (.inl false))) :
    ins.map (fun u => w.getD u false) = (ins.map fun u => m.getD u (.inl false)).map (evalWVal w') := by
  rw [List.map_map]
  apply List.map_congr_left
  intro u _
  exact heq u

theorem stepGate_len_le (n : ℕ) (acc : List Gate × List WVal) (g : Gate) :
    (stepGate n acc g).1.length ≤ acc.1.length + 1 := by
  unfold stepGate
  cases g.op <;> dsimp
  · split_ifs
    · simp
    · cases extractWires _ with
      | nil => simp
      | cons a tl => cases tl <;> simp
  · split_ifs
    · simp
    · cases extractWires _ with
      | nil => simp
      | cons a tl => cases tl <;> simp
  · cases List.headD _ _ <;> simp
  · simp
  · simp

theorem foldl_stepGate_len_le (n : ℕ) (gs : List Gate) (acc : List Gate × List WVal) :
    (gs.foldl (stepGate n) acc).1.length ≤ acc.1.length + gs.length := by
  induction gs generalizing acc with
  | nil => simp
  | cons g r ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 := stepGate_len_le n acc g
    have h2 := ih (stepGate n acc g)
    omega

theorem stepGate_simInv (n : ℕ) (x : List Bool) (hx : x.length = n)
    (w : List Bool) (gs' : List Gate) (m : List WVal) (g : Gate)
    (hg : ValidGateOp g) (hinv : SimInv n x w gs' m) :
    let res := stepGate n (gs', m) g
    SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) res.1 res.2 := by
  rcases hinv with ⟨hfan, hwlen, hvm, heq⟩
  set w' := Circuit.wires ⟨gs', 0⟩ x
  have hw'len : w'.length = n + gs'.length := by rw [wires_length, hx]
  set vs := g.inputs.map (fun u => m.getD u (.inl false))
  have hmap : g.inputs.map (fun u => w.getD u false) = vs.map (evalWVal w') :=
    evalWVal_map_inputs w w' m g.inputs heq
  have hvm_vs : ∀ v ∈ vs, match v with | .inl _ => True | .inr idx => idx < n + gs'.length := by
    intro v hv
    rcases List.mem_map.1 hv with ⟨u, _, rfl⟩
    rcases getD_mem_or_const m u with hm | hc
    · exact hvm _ hm
    · rw [hc]; trivial
  have hsame : ∀ (vnew : WVal),
      (match vnew with | .inl _ => True | .inr idx => idx < n + gs'.length) →
      (evalWVal w' vnew = g.op.eval (g.inputs.map fun u => w.getD u false)) →
      SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) gs' (m ++ [vnew]) := by
    intro vnew hvnew heval
    refine ⟨hfan, by simp [hwlen], ?_, ?_⟩
    · intro v hv
      rcases List.mem_append.1 hv with hm | hs
      · exact hvm v hm
      · rw [List.mem_singleton.1 hs]; exact hvnew
    · intro k
      rw [list_getD_append_right, list_getD_append_right, hwlen]
      split_ifs with h1 h2
      · exact heq k
      · exact heval.symm
      · rfl
  have hemit : ∀ (gnew : Gate),
      ValidGateOp gnew →
      (gnew.op.eval (gnew.inputs.map fun u => w'.getD u false) = g.op.eval (g.inputs.map fun u => w.getD u false)) →
      SimInv n x (w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)])
        (gs' ++ [gnew]) (m ++ [.inr (n + gs'.length)]) := by
    intro gnew hgnew heval
    refine ⟨?_, by simp [hwlen], ?_, ?_⟩
    · intro g0 hg0
      rcases List.mem_append.1 hg0 with h0 | h0
      · exact hfan g0 h0
      · rw [List.mem_singleton.1 h0]; exact hgnew
    · intro v hv
      rcases List.mem_append.1 hv with hm | hs
      · exact validMap_mono (by simp) hvm v hm
      · rw [List.mem_singleton.1 hs]; simp
    · intro k
      rw [wires_append_singleton, list_getD_append_right, list_getD_append_right, hwlen]
      split_ifs with h1 h2
      · rw [heq k]
        have hvk : match m.getD k (.inl false) with | .inl _ => True | .inr idx => idx < w'.length := by
          rw [hw'len]
          rcases getD_mem_or_const m k with hm | hc
          · exact hvm _ hm
          · rw [hc]; trivial
        exact (evalWVal_append w' _ _ hvk).symm
      · simp only [evalWVal]
        rw [list_getD_append_right, hw'len]
        have hnot : ¬ (n + gs'.length < n + gs'.length) := by omega
        simp only [hnot, ite_false, ite_true]
        exact heval.symm
      · rfl
  rcases hg with ⟨hop, hlen⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · simp only [stepGate, hop]
    split_ifs with hcf
    · simpa [hop] using hsame (.inl false) trivial (by rw [hop, GateOp.eval, hmap]; exact (hasConst_false_and w' vs hcf).symm)
    · have hcf' : hasConst false vs = false := Bool.eq_false_iff.2 hcf
      have hev := extractWires_and w' vs hcf'
      have hwl : (extractWires vs).length ≤ 2 := by
        have := extractWires_length_le vs
        have : vs.length = g.inputs.length := List.length_map ..
        omega
      cases hws : extractWires vs with
      | nil =>
        simpa [hop] using hsame (.inl true) trivial (by rw [hop, GateOp.eval, hmap, hev, hws]; rfl)
      | cons a tl =>
        cases tl with
        | nil =>
          have ha : .inr a ∈ vs := extractWires_mem (by rw [hws]; exact List.mem_cons_self)
          have hal : a < n + gs'.length := hvm_vs (.inr a) ha
          simpa [hop] using hsame (.inr a) hal (by rw [hop, GateOp.eval, hmap, hev, hws]; simp [evalWVal])
        | cons b tl2 =>
          simpa [hop] using hemit ⟨.and, a :: b :: tl2⟩ ⟨by simp, by rw [← hws]; exact hwl⟩
            (by rw [hop, GateOp.eval, GateOp.eval, hmap, hev, hws])
  · simp only [stepGate, hop]
    split_ifs with hct
    · simpa [hop] using hsame (.inl true) trivial (by rw [hop, GateOp.eval, hmap]; exact (hasConst_true_or w' vs hct).symm)
    · have hct' : hasConst true vs = false := Bool.eq_false_iff.2 hct
      have hev := extractWires_or w' vs hct'
      have hwl : (extractWires vs).length ≤ 2 := by
        have := extractWires_length_le vs
        have : vs.length = g.inputs.length := List.length_map ..
        omega
      cases hws : extractWires vs with
      | nil =>
        simpa [hop] using hsame (.inl false) trivial (by rw [hop, GateOp.eval, hmap, hev, hws]; rfl)
      | cons a tl =>
        cases tl with
        | nil =>
          have ha : .inr a ∈ vs := extractWires_mem (by rw [hws]; exact List.mem_cons_self)
          have hal : a < n + gs'.length := hvm_vs (.inr a) ha
          simpa [hop] using hsame (.inr a) hal (by rw [hop, GateOp.eval, hmap, hev, hws]; simp [evalWVal])
        | cons b tl2 =>
          simpa [hop] using hemit ⟨.or, a :: b :: tl2⟩ ⟨by simp, by rw [← hws]; exact hwl⟩
            (by rw [hop, GateOp.eval, GateOp.eval, hmap, hev, hws])
  · simp only [stepGate, hop]
    cases hv : vs.headD (.inl false) with
    | inl b =>
      simpa [hop] using hsame (.inl (!b)) trivial (by
        rw [hop, GateOp.eval, hmap]
        cases hvs : vs with
        | nil => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl
        | cons v r => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl)
    | inr idx =>
      simpa [hop] using hemit ⟨.not, [idx]⟩ ⟨by simp, by simp⟩ (by
        rw [hop, GateOp.eval, GateOp.eval, hmap]
        cases hvs : vs with
        | nil => rw [hvs] at hv; simp [List.headD] at hv
        | cons v r => rw [hvs] at hv; simp [List.headD] at hv; subst hv; rfl)

theorem stepGate_map_append (n : ℕ) (acc : List Gate × List WVal) (g : Gate) :
    ∃ v, (stepGate n acc g).2 = acc.2 ++ [v] := by
  unfold stepGate
  cases g.op <;> dsimp
  · split_ifs
    · exact ⟨_, rfl⟩
    · cases extractWires _ with
      | nil => exact ⟨_, rfl⟩
      | cons a tl => cases tl <;> exact ⟨_, rfl⟩
  · split_ifs
    · exact ⟨_, rfl⟩
    · cases extractWires _ with
      | nil => exact ⟨_, rfl⟩
      | cons a tl => cases tl <;> exact ⟨_, rfl⟩
  · cases List.headD _ _ <;> exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩

theorem stepGate_drops_of_const_in (n : ℕ) (gs' : List Gate) (m : List WVal) (g : Gate)
    (hg : ValidGateOp g) (u : ℕ) (hu : u ∈ usedInputs g) (b : Bool) (hm : m.getD u (.inl false) = .inl b) :
    (stepGate n (gs', m) g).1.length = gs'.length := by
  rcases hg with ⟨hop, hlen⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · simp only [usedInputs, hop] at hu
    have hmem : .inl b ∈ g.inputs.map (fun v => m.getD v (.inl false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hlt := extractWires_length_lt_of_const hmem
    have hle1 : (extractWires (g.inputs.map fun v => m.getD v (.inl false))).length ≤ 1 := by
      have : (g.inputs.map fun v => m.getD v (.inl false)).length = g.inputs.length := List.length_map ..
      omega
    simp only [stepGate, hop]
    split_ifs
    · rfl
    · cases hws : extractWires (g.inputs.map fun v => m.getD v (.inl false)) with
      | nil => rfl
      | cons a tl =>
        cases tl with
        | nil => rfl
        | cons b2 tl2 => rw [hws] at hle1; simp at hle1
  · simp only [usedInputs, hop] at hu
    have hmem : .inl b ∈ g.inputs.map (fun v => m.getD v (.inl false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hlt := extractWires_length_lt_of_const hmem
    have hle1 : (extractWires (g.inputs.map fun v => m.getD v (.inl false))).length ≤ 1 := by
      have : (g.inputs.map fun v => m.getD v (.inl false)).length = g.inputs.length := List.length_map ..
      omega
    simp only [stepGate, hop]
    split_ifs
    · rfl
    · cases hws : extractWires (g.inputs.map fun v => m.getD v (.inl false)) with
      | nil => rfl
      | cons a tl =>
        cases tl with
        | nil => rfl
        | cons b2 tl2 => rw [hws] at hle1; simp at hle1
  · simp only [usedInputs, hop] at hu
    cases hgi : g.inputs with
    | nil => rw [hgi] at hu; simp at hu
    | cons a tl =>
      rw [hgi] at hu
      simp only [List.take, List.mem_singleton] at hu
      subst hu
      simp only [stepGate, hop, hgi, List.map_cons, List.headD_cons, hm]

theorem foldl_stepGate_inv (n : ℕ) (x : List Bool) (hx : x.length = n)
    (gs : List Gate) (hgs : ∀ g ∈ gs, ValidGateOp g)
    (w : List Bool) (gs' : List Gate) (m : List WVal)
    (hinv : SimInv n x w gs' m) :
    let res := gs.foldl (stepGate n) (gs', m)
    let wf := gs.foldl (fun w0 g => w0 ++ [g.op.eval (g.inputs.map fun u => w0.getD u false)]) w
    SimInv n x wf res.1 res.2 := by
  induction gs generalizing w gs' m with
  | nil => exact hinv
  | cons g rest ih =>
    have hg : ValidGateOp g := hgs g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, ValidGateOp g0 := fun g0 h0 => hgs g0 (List.mem_cons_of_mem _ h0)
    have h1 := stepGate_simInv n x hx w gs' m g hg hinv
    exact ih hrest _ (stepGate n (gs', m) g).1 (stepGate n (gs', m) g).2 h1

theorem foldl_stepGate_drops (n : ℕ) (gs : List Gate) (hgs : ∀ g ∈ gs, ValidGateOp g)
    (u : ℕ) (b : Bool) (gs' : List Gate) (m : List WVal)
    (hu : u < m.length) (hm : m.getD u (.inl false) = .inl b)
    (hused : ∃ g ∈ gs, u ∈ usedInputs g) :
    (gs.foldl (stepGate n) (gs', m)).1.length + 1 ≤ gs'.length + gs.length := by
  induction gs generalizing gs' m with
  | nil => rcases hused with ⟨g, hg, _⟩; simp at hg
  | cons g rest ih =>
    have hg : ValidGateOp g := hgs g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, ValidGateOp g0 := fun g0 h0 => hgs g0 (List.mem_cons_of_mem _ h0)
    obtain ⟨vnew, hvnew⟩ := stepGate_map_append n (gs', m) g
    have hstep_le : (stepGate n (gs', m) g).1.length ≤ gs'.length + 1 := stepGate_len_le n (gs', m) g
    rcases hused with ⟨g0, hg0, hu0⟩
    rcases List.mem_cons.1 hg0 with rfl | hmem
    · have hdrop := stepGate_drops_of_const_in n gs' m g0 hg u hu0 b hm
      have h2 := foldl_stepGate_len_le n rest (stepGate n (gs', m) g0)
      simp only [List.foldl_cons, List.length_cons]
      omega
    · have hu' : u < (stepGate n (gs', m) g).2.length := by rw [hvnew]; simp; omega
      have hm' : (stepGate n (gs', m) g).2.getD u (.inl false) = .inl b := by
        rw [hvnew, getD_of_lt_append _ _ _ u hu, hm]
      have h2 := ih hrest (stepGate n (gs', m) g).1 (stepGate n (gs', m) g).2 hu' hm' ⟨g0, hmem, hu0⟩
      simp only [Prod.mk.eta] at h2
      simp only [List.foldl_cons, List.length_cons]
      omega

theorem wires_eq_of_unused (i : ℕ) (gs : List Gate)
    (hunused : ∀ g ∈ gs, i ∉ usedInputs g)
    (w1 w2 : List Bool) (hlen : w1.length = w2.length) (hi : i < w1.length)
    (heq : ∀ k, k ≠ i → w1.getD k false = w2.getD k false) :
    let f1 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w1
    let f2 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w2
    ∀ k, k ≠ i → f1.getD k false = f2.getD k false := by
  induction gs generalizing w1 w2 with
  | nil => exact heq
  | cons g rest ih =>
    have hgi : i ∉ usedInputs g := hunused g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, i ∉ usedInputs g0 := fun g0 h0 => hunused g0 (List.mem_cons_of_mem _ h0)
    have hgeval : g.op.eval (g.inputs.map fun u => w1.getD u false) =
                  g.op.eval (g.inputs.map fun u => w2.getD u false) := by
      cases hop : g.op with
      | not =>
        simp only [usedInputs, hop] at hgi
        cases hgin : g.inputs with
        | nil => rfl
        | cons a tl =>
          rw [hgin] at hgi
          simp only [List.take, List.mem_singleton] at hgi
          simp only [GateOp.eval, List.map_cons, List.headD_cons, heq a (Ne.symm hgi)]
      | and =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | or =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | mod m =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
      | maj =>
        simp only [usedInputs, hop] at hgi
        congr 1
        apply List.map_congr_left
        intro u hu
        exact heq u (fun h => hgi (h ▸ hu))
    apply ih hrest
    · simp [hlen]
    · simp; omega
    · intro k hk
      rw [list_getD_append_right, list_getD_append_right, hlen, hgeval]
      split_ifs with h1 h2
      · exact heq k hk
      · rfl
      · rfl

theorem initMap_simInv (n : ℕ) (i : Fin (n + 1)) (c : Bool) (x : Fin n → Bool) :
    SimInv n (List.ofFn x) (List.ofFn (insertBit i c x)) [] (initMap n i.val c) := by
  refine ⟨by simp, by simp [initMap], ?_, ?_⟩
  · intro v hv
    rcases List.mem_map.1 hv with ⟨k, hk, rfl⟩
    have hkl : k < n + 1 := List.mem_range.1 hk
    dsimp
    split_ifs with h1 h2
    · trivial
    · simp; omega
    · simp at h1; simp; omega
  · intro k
    have hlen_x : (List.ofFn (insertBit i c x)).length = n + 1 := List.length_ofFn
    have hlen_m : (initMap n i.val c).length = n + 1 := by simp [initMap]
    by_cases hk : k < n + 1
    · rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
      simp only [List.getElem_ofFn, initMap, List.getElem_map, List.getElem_range, insertBit]
      by_cases h1 : k = i.val
      · simp [h1, evalWVal]
      · by_cases h2 : k < i.val
        · simp only [h1, h2, dite_false, dite_true, beq_iff_eq, ite_false, ite_true, evalWVal, Circuit.wires, List.foldl_nil]
          rw [List.getD_eq_getElem _ _ (by simp; omega)]
          simp
        · simp only [h1, h2, dite_false, beq_iff_eq, ite_false, evalWVal, Circuit.wires, List.foldl_nil]
          rw [List.getD_eq_getElem _ _ (by simp; omega)]
          simp
    · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      rfl

theorem size_ge_add_one_of_restrict {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool)
    (i : Fin (n + 1)) (c : Bool)
    (hdep : ∃ x : Fin n → Bool, f (insertBit i false x) ≠ f (insertBit i true x))
    (hnc : ∃ x1 x2 : Fin n → Bool, f (insertBit i c x1) ≠ f (insertBit i c x2))
    (lb : ℕ)
    (hsub : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i c x)) t' → lb ≤ t') :
    ∀ t : ℕ, HasCircuitSize (n + 1) f t → lb + 1 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hgs : ∀ g ∈ C.gates, ValidGateOp g := hfan
  set res := C.gates.foldl (stepGate n) ([], initMap n i.val c) with hres_def
  have hsim : ∀ x : Fin n → Bool,
      SimInv n (List.ofFn x) (C.wires (List.ofFn (insertBit i c x))) res.1 res.2 := by
    intro x
    have h := foldl_stepGate_inv n (List.ofFn x) List.length_ofFn C.gates hgs
      (List.ofFn (insertBit i c x)) [] (initMap n i.val c) (initMap_simInv n i c x)
    simpa [Circuit.wires, hres_def] using h
  cases hout : res.2.getD C.output (.inl false) with
  | inl b =>
    rcases hnc with ⟨x1, x2, hne⟩
    have h1 : f (insertBit i c x1) = b := by
      rw [← hev (insertBit i c x1), Circuit.eval, (hsim x1).2.2.2 C.output, hout]; rfl
    have h2 : f (insertBit i c x2) = b := by
      rw [← hev (insertBit i c x2), Circuit.eval, (hsim x2).2.2.2 C.output, hout]; rfl
    exact absurd (h1.trans h2.symm) hne
  | inr out' =>
    have hused : ∃ g ∈ C.gates, i.val ∈ usedInputs g := by
      by_contra hno
      push Not at hno
      have hout_ne : C.output ≠ i.val := by
        intro heq_out
        have hmi : (initMap n i.val c).getD i.val (.inl false) = .inl c := by
          rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]
          simp [initMap]
        have hpres : ∀ (l : List Gate) (a : List Gate × List WVal),
            i.val < a.2.length → a.2.getD i.val (.inl false) = .inl c →
            (l.foldl (stepGate n) a).2.getD i.val (.inl false) = .inl c := by
          intro l
          induction l with
          | nil => intro a _ h; exact h
          | cons g r ih =>
            intro a hlt hm
            obtain ⟨v, hv⟩ := stepGate_map_append n a g
            apply ih
            · rw [hv]; simp; omega
            · rw [hv, getD_of_lt_append _ _ _ i.val hlt, hm]
        have hfin : res.2.getD i.val (.inl false) = .inl c :=
          hpres C.gates ([], initMap n i.val c) (by simp [initMap]; omega) hmi
        rw [← heq_out] at hfin
        rw [hfin] at hout
        cases hout
      rcases hdep with ⟨x0, hne⟩
      have h01 := wires_eq_of_unused i.val C.gates hno
        (List.ofFn (insertBit i false x0)) (List.ofFn (insertBit i true x0))
        (by simp) (by simp; omega) (by
          intro k hk
          by_cases hkn : k < n + 1
          · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
            simp only [List.getElem_ofFn, insertBit, hk, dite_false]
          · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)])
      have hsame_ev : C.eval (List.ofFn (insertBit i false x0)) = C.eval (List.ofFn (insertBit i true x0)) :=
        h01 C.output hout_ne
      rw [hev, hev] at hsame_ev
      exact hne hsame_ev
    have hmi : (initMap n i.val c).getD i.val (.inl false) = .inl c := by
      rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]
      simp [initMap]
    have hdrop : res.1.length + 1 ≤ C.gates.length := by
      have h := foldl_stepGate_drops n C.gates hgs i.val c [] (initMap n i.val c)
        (by simp [initMap]; omega) hmi hused
      simpa [hres_def] using h
    have hC' : HasCircuitSize n (fun x => f (insertBit i c x)) res.1.length := by
      refine ⟨⟨res.1, out'⟩, (hsim (fun _ => false)).1, le_refl _, ?_⟩
      intro x
      dsimp only
      rw [← hev (insertBit i c x)]
      unfold Circuit.eval
      rw [(hsim x).2.2.2 C.output, hout]
      rfl
    have hlb := hsub res.1.length hC'
    have hsz' : C.gates.length ≤ t := hsz
    omega



theorem hasConst_of_mem {b : Bool} {vs : List WVal} (h : .inl b ∈ vs) : hasConst b vs = true := by
  induction vs with
  | nil => simp at h
  | cons v r ih =>
    rcases List.mem_cons.1 h with rfl | hr
    · simp [hasConst]
    · cases v <;> simp [hasConst, ih hr]

theorem foldl_stepGate_map_len (n : ℕ) (gs : List Gate) (a : List Gate × List WVal) :
    (gs.foldl (stepGate n) a).2.length = a.2.length + gs.length := by
  induction gs generalizing a with
  | nil => simp
  | cons g r ih =>
    obtain ⟨v, hv⟩ := stepGate_map_append n a g
    rw [List.foldl_cons, ih, hv, List.length_append, List.length_singleton, List.length_cons]
    omega

theorem foldl_stepGate_preserves_const (n : ℕ) (gs : List Gate) (a : List Gate × List WVal)
    (u : ℕ) (b : Bool) (hlt : u < a.2.length) (hm : a.2.getD u (.inl false) = .inl b) :
    (gs.foldl (stepGate n) a).2.getD u (.inl false) = .inl b := by
  induction gs generalizing a with
  | nil => exact hm
  | cons g r ih =>
    obtain ⟨v, hv⟩ := stepGate_map_append n a g
    apply ih
    · rw [hv]; simp; omega
    · rw [hv, getD_of_lt_append _ _ _ u hlt, hm]

theorem stepGate_const_out (n : ℕ) (gs' : List Gate) (m : List WVal) (g : Gate)
    (hg : ValidGateOp g) (u : ℕ) (hu : u ∈ usedInputs g) (c : Bool)
    (hm : m.getD u (.inl false) = .inl c)
    (hc : (g.op = .and → c = false) ∧ (g.op = .or → c = true)) :
    ∃ b1 : Bool, (stepGate n (gs', m) g).1 = gs' ∧ (stepGate n (gs', m) g).2 = m ++ [.inl b1] := by
  rcases hg with ⟨hop, _⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with hop | hop | hop
  · have hcf : c = false := hc.1 hop
    subst hcf
    simp only [usedInputs, hop] at hu
    have hmem : .inl false ∈ g.inputs.map (fun v => m.getD v (.inl false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hhc : hasConst false (g.inputs.map fun v => m.getD v (.inl false)) = true :=
      hasConst_of_mem hmem
    exact ⟨false, by simp only [stepGate, hop, hhc, ↓reduceIte], by simp only [stepGate, hop, hhc, ↓reduceIte]⟩
  · have hct : c = true := hc.2 hop
    subst hct
    simp only [usedInputs, hop] at hu
    have hmem : .inl true ∈ g.inputs.map (fun v => m.getD v (.inl false)) :=
      List.mem_map.2 ⟨u, hu, hm⟩
    have hhc : hasConst true (g.inputs.map fun v => m.getD v (.inl false)) = true :=
      hasConst_of_mem hmem
    exact ⟨true, by simp only [stepGate, hop, hhc, ↓reduceIte], by simp only [stepGate, hop, hhc, ↓reduceIte]⟩
  · simp only [usedInputs, hop] at hu
    cases hgi : g.inputs with
    | nil => rw [hgi] at hu; simp at hu
    | cons a tl =>
      rw [hgi] at hu
      simp only [List.take, List.mem_singleton] at hu
      subst hu
      exact ⟨!c, by simp only [stepGate, hop, hgi, List.map_cons, List.headD_cons, hm], by simp only [stepGate, hop, hgi, List.map_cons, List.headD_cons, hm]⟩

theorem list_split_first_used (u : ℕ) (gs : List Gate) (h : ∃ g ∈ gs, u ∈ usedInputs g) :
    ∃ pre g post, gs = pre ++ g :: post ∧ (∀ g0 ∈ pre, u ∉ usedInputs g0) ∧ u ∈ usedInputs g := by
  induction gs with
  | nil => rcases h with ⟨g, hg, _⟩; simp at hg
  | cons g rest ih =>
    by_cases hgu : u ∈ usedInputs g
    · exact ⟨[], g, rest, rfl, by simp, hgu⟩
    · have hrest : ∃ g0 ∈ rest, u ∈ usedInputs g0 := by
        rcases h with ⟨g0, hg0, hu0⟩
        rcases List.mem_cons.1 hg0 with rfl | hr
        · exact absurd hu0 hgu
        · exact ⟨g0, hr, hu0⟩
      obtain ⟨pre, g1, post, hsplit, hpre, hg1⟩ := ih hrest
      refine ⟨g :: pre, g1, post, by simp [hsplit], ?_, hg1⟩
      intro g0 hg0
      rcases List.mem_cons.1 hg0 with rfl | hr
      · exact hgu
      · exact hpre g0 hr

theorem wires_eq_of_unused2 (u1 u2 : ℕ) (gs : List Gate)
    (hunused : ∀ g ∈ gs, u1 ∉ usedInputs g ∧ u2 ∉ usedInputs g)
    (w1 w2 : List Bool) (hlen : w1.length = w2.length)
    (heq : ∀ k, k ≠ u1 → k ≠ u2 → w1.getD k false = w2.getD k false) :
    let f1 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w1
    let f2 := gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w2
    ∀ k, k ≠ u1 → k ≠ u2 → f1.getD k false = f2.getD k false := by
  induction gs generalizing w1 w2 with
  | nil => exact heq
  | cons g rest ih =>
    have hgi := hunused g List.mem_cons_self
    have hrest : ∀ g0 ∈ rest, u1 ∉ usedInputs g0 ∧ u2 ∉ usedInputs g0 :=
      fun g0 h0 => hunused g0 (List.mem_cons_of_mem _ h0)
    have hgeval : g.op.eval (g.inputs.map fun u => w1.getD u false) =
                  g.op.eval (g.inputs.map fun u => w2.getD u false) := by
      cases hop : g.op with
      | not =>
        simp only [usedInputs, hop] at hgi
        cases hgin : g.inputs with
        | nil => rfl
        | cons a tl =>
          rw [hgin] at hgi
          simp only [List.take, List.mem_singleton] at hgi
          simp only [GateOp.eval, List.map_cons, List.headD_cons, heq a (Ne.symm hgi.1) (Ne.symm hgi.2)]
      | and =>
        simp only [usedInputs, hop] at hgi
        congr 1; apply List.map_congr_left; intro u hu
        exact heq u (fun h => hgi.1 (h ▸ hu)) (fun h => hgi.2 (h ▸ hu))
      | or =>
        simp only [usedInputs, hop] at hgi
        congr 1; apply List.map_congr_left; intro u hu
        exact heq u (fun h => hgi.1 (h ▸ hu)) (fun h => hgi.2 (h ▸ hu))
      | mod m =>
        simp only [usedInputs, hop] at hgi
        congr 1; apply List.map_congr_left; intro u hu
        exact heq u (fun h => hgi.1 (h ▸ hu)) (fun h => hgi.2 (h ▸ hu))
      | maj =>
        simp only [usedInputs, hop] at hgi
        congr 1; apply List.map_congr_left; intro u hu
        exact heq u (fun h => hgi.1 (h ▸ hu)) (fun h => hgi.2 (h ▸ hu))
    apply ih hrest
    · simp [hlen]
    · intro k hk1 hk2
      rw [list_getD_append_right, list_getD_append_right, hlen, hgeval]
      split_ifs with h1 h2
      · exact heq k hk1 hk2
      · rfl
      · rfl

theorem size_ge_add_two_of_restrict {n : ℕ} (f : (Fin (n + 1) → Bool) → Bool)
    (i : Fin (n + 1))
    (hdep : ∃ x : Fin n → Bool, f (insertBit i false x) ≠ f (insertBit i true x))
    (hnc0 : ∃ x1 x2 : Fin n → Bool, f (insertBit i false x1) ≠ f (insertBit i false x2))
    (hnc1 : ∃ x1 x2 : Fin n → Bool, f (insertBit i true x1) ≠ f (insertBit i true x2))
    (lb : ℕ)
    (hsub0 : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i false x)) t' → lb ≤ t')
    (hsub1 : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i true x)) t' → lb ≤ t') :
    ∀ t : ℕ, HasCircuitSize (n + 1) f t → lb + 2 ≤ t := by
  rintro t ⟨C, hfan, hsz, hev⟩
  have hgs : ∀ g ∈ C.gates, ValidGateOp g := hfan
  have hused : ∃ g ∈ C.gates, i.val ∈ usedInputs g := by
    by_contra hno
    push Not at hno
    have hout_ne : C.output ≠ i.val := by
      intro heq_out
      rcases hnc0 with ⟨x1, x2, hne⟩
      have hsim0 := foldl_stepGate_inv n (List.ofFn x1) List.length_ofFn C.gates hgs
        (List.ofFn (insertBit i false x1)) [] (initMap n i.val false) (initMap_simInv n i false x1)
      have hsim1 := foldl_stepGate_inv n (List.ofFn x2) List.length_ofFn C.gates hgs
        (List.ofFn (insertBit i false x2)) [] (initMap n i.val false) (initMap_simInv n i false x2)
      have hmi : (initMap n i.val false).getD i.val (.inl false) = .inl false := by
        rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]; simp [initMap]
      have hfin := foldl_stepGate_preserves_const n C.gates ([], initMap n i.val false) i.val false (by simp [initMap]; omega) hmi
      have h1 : f (insertBit i false x1) = false := by
        rw [← hev (insertBit i false x1)]; unfold Circuit.eval Circuit.wires
        rw [hsim0.2.2.2 C.output, heq_out, hfin]; rfl
      have h2 : f (insertBit i false x2) = false := by
        rw [← hev (insertBit i false x2)]; unfold Circuit.eval Circuit.wires
        rw [hsim1.2.2.2 C.output, heq_out, hfin]; rfl
      exact hne (h1.trans h2.symm)
    rcases hdep with ⟨x0, hne⟩
    have h01 := wires_eq_of_unused i.val C.gates hno
      (List.ofFn (insertBit i false x0)) (List.ofFn (insertBit i true x0))
      (by simp) (by simp; omega) (by
        intro k hk
        by_cases hkn : k < n + 1
        · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
          simp only [List.getElem_ofFn, insertBit, hk, dite_false]
        · rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)])
    have hsame_ev : C.eval (List.ofFn (insertBit i false x0)) = C.eval (List.ofFn (insertBit i true x0)) :=
      h01 C.output hout_ne
    rw [hev, hev] at hsame_ev
    exact hne hsame_ev
  obtain ⟨pre, g1, post, hsplit, hpre_un, hg1_u⟩ := list_split_first_used i.val C.gates hused
  let c : Bool := match g1.op with | .or => true | _ => false
  have hc_cond : (g1.op = .and → c = false) ∧ (g1.op = .or → c = true) := by
    cases hop : g1.op <;> simp [c, hop]
  have hnc_c : ∃ x1 x2 : Fin n → Bool, f (insertBit i c x1) ≠ f (insertBit i c x2) := by
    cases c with
    | false => exact hnc0
    | true => exact hnc1
  have hsub_c : ∀ t' : ℕ, HasCircuitSize n (fun x => f (insertBit i c x)) t' → lb ≤ t' := by
    cases c with
    | false => exact hsub0
    | true => exact hsub1
  set acc0 := pre.foldl (stepGate n) ([], initMap n i.val c) with hacc0_def
  set acc1 := stepGate n acc0 g1 with hacc1_def
  set res := post.foldl (stepGate n) acc1 with hres_def
  have hres_eq : C.gates.foldl (stepGate n) ([], initMap n i.val c) = res := by
    rw [hsplit, List.foldl_append, List.foldl_cons]
  have hsim : ∀ x : Fin n → Bool,
      SimInv n (List.ofFn x) (C.wires (List.ofFn (insertBit i c x))) res.1 res.2 := by
    intro x
    have h := foldl_stepGate_inv n (List.ofFn x) List.length_ofFn C.gates hgs
      (List.ofFn (insertBit i c x)) [] (initMap n i.val c) (initMap_simInv n i c x)
    simpa [Circuit.wires, hres_eq] using h
  have hmi : (initMap n i.val c).getD i.val (.inl false) = .inl c := by
    rw [List.getD_eq_getElem _ _ (by simp [initMap]; omega)]; simp [initMap]
  have hacc0_len : acc0.2.length = n + 1 + pre.length := by
    rw [hacc0_def, foldl_stepGate_map_len]; simp [initMap]
  have hacc0_i : acc0.2.getD i.val (.inl false) = .inl c :=
    foldl_stepGate_preserves_const n pre ([], initMap n i.val c) i.val c (by simp [initMap]; omega) hmi
  have hg1_v : ValidGateOp g1 := hgs g1 (by rw [hsplit]; simp)
  have hpost_v : ∀ g ∈ post, ValidGateOp g := fun g hg => hgs g (by rw [hsplit]; simp [hg])
  obtain ⟨b1, hacc1_g, hacc1_m⟩ := stepGate_const_out n acc0.1 acc0.2 g1 hg1_v i.val hg1_u c hacc0_i hc_cond
  have hacc1_len : acc1.2.length = n + 1 + pre.length + 1 := by
    rw [hacc1_def, hacc1_m, List.length_append, List.length_singleton, hacc0_len]
  have hacc1_i : acc1.2.getD i.val (.inl false) = .inl c := by
    rw [hacc1_def, hacc1_m, getD_of_lt_append _ _ _ i.val (by omega), hacc0_i]
  set w1 : ℕ := n + 1 + pre.length
  have hacc1_w1 : acc1.2.getD w1 (.inl false) = .inl b1 := by
    rw [hacc1_def, hacc1_m, list_getD_append_right]
    simp [hacc0_len, w1]
  cases hout : res.2.getD C.output (.inl false) with
  | inl b =>
    rcases hnc_c with ⟨x1, x2, hne⟩
    have h1 : f (insertBit i c x1) = b := by
      rw [← hev (insertBit i c x1), Circuit.eval, (hsim x1).2.2.2 C.output, hout]; rfl
    have h2 : f (insertBit i c x2) = b := by
      rw [← hev (insertBit i c x2), Circuit.eval, (hsim x2).2.2.2 C.output, hout]; rfl
    exact absurd (h1.trans h2.symm) hne
  | inr out' =>
    have hout_ne_i : C.output ≠ i.val := by
      intro heq_o
      have hfin := foldl_stepGate_preserves_const n post acc1 i.val c (by omega) hacc1_i
      rw [← hres_def, ← heq_o] at hfin; rw [hfin] at hout; cases hout
    have hout_ne_w1 : C.output ≠ w1 := by
      intro heq_o
      have hfin := foldl_stepGate_preserves_const n post acc1 w1 b1 (by omega) hacc1_w1
      rw [← hres_def, ← heq_o] at hfin; rw [hfin] at hout; cases hout
    have hpost_used : ∃ g2 ∈ post, i.val ∈ usedInputs g2 ∨ w1 ∈ usedInputs g2 := by
      by_contra hno
      push Not at hno
      rcases hdep with ⟨x0, hne⟩
      let w0_init := List.ofFn (insertBit i false x0)
      let w1_init := List.ofFn (insertBit i true x0)
      have hpre_eq := wires_eq_of_unused i.val pre hpre_un w0_init w1_init
        (by simp [w0_init, w1_init]) (by simp [w0_init]; omega) (by
          intro k hk
          by_cases hkn : k < n + 1
          · rw [List.getD_eq_getElem _ _ (by simp [w0_init]; omega), List.getD_eq_getElem _ _ (by simp [w1_init]; omega)]
            simp only [w0_init, w1_init, List.getElem_ofFn, insertBit, hk, dite_false]
          · rw [List.getD_eq_default _ _ (by simp [w0_init]; omega), List.getD_eq_default _ _ (by simp [w1_init]; omega)])
      let wf0 := pre.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w0_init
      let wf1 := pre.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun u => w.getD u false)]) w1_init
      have hlen_wf0 : wf0.length = w1 := by
        have := wires_length pre w0_init; simpa [Circuit.wires, wf0, w0_init, w1] using this
      have hlen_wf1 : wf1.length = w1 := by
        have := wires_length pre w1_init; simpa [Circuit.wires, wf1, w1_init, w1] using this
      let wg0 := wf0 ++ [g1.op.eval (g1.inputs.map fun u => wf0.getD u false)]
      let wg1 := wf1 ++ [g1.op.eval (g1.inputs.map fun u => wf1.getD u false)]
      have hwg_eq : ∀ k, k ≠ i.val → k ≠ w1 → wg0.getD k false = wg1.getD k false := by
        intro k hki hkw1
        simp only [wg0, wg1, list_getD_append_right, hlen_wf0, hlen_wf1, hkw1, ite_false]
        split_ifs
        · exact hpre_eq k hki
        · rfl
      have hpost_eq := wires_eq_of_unused2 i.val w1 post hno wg0 wg1 (by simp [wg0, wg1, hlen_wf0, hlen_wf1]) hwg_eq
      have hsame_ev : C.eval w0_init = C.eval w1_init := by
        unfold Circuit.eval Circuit.wires
        rw [hsplit, List.foldl_append, List.foldl_cons, List.foldl_append, List.foldl_cons]
        exact hpost_eq C.output hout_ne_i hout_ne_w1
      rw [hev, hev] at hsame_ev
      exact hne hsame_ev
    have hacc0_g_le : acc0.1.length ≤ pre.length := by
      have := foldl_stepGate_len_le n pre ([], initMap n i.val c)
      simpa [hacc0_def] using this
    have hacc1_g_le : acc1.1.length ≤ pre.length := by
      rw [hacc1_def, hacc1_g]; exact hacc0_g_le
    have hres_drop : res.1.length + 1 ≤ acc1.1.length + post.length := by
      rcases hpost_used with ⟨g2, hg2, hiu | hw1u⟩
      · exact foldl_stepGate_drops n post hpost_v i.val c acc1.1 acc1.2 (by omega) hacc1_i ⟨g2, hg2, hiu⟩
      · exact foldl_stepGate_drops n post hpost_v w1 b1 acc1.1 acc1.2 (by omega) hacc1_w1 ⟨g2, hg2, hw1u⟩
    have hlen_C : C.gates.length = pre.length + 1 + post.length := by
      rw [hsplit]; simp; omega
    have hC' : HasCircuitSize n (fun x => f (insertBit i c x)) res.1.length := by
      refine ⟨⟨res.1, out'⟩, (hsim (fun _ => false)).1, le_refl _, ?_⟩
      intro x
      dsimp only
      rw [← hev (insertBit i c x)]
      unfold Circuit.eval
      rw [(hsim x).2.2.2 C.output, hout]
      rfl
    have hlb := hsub_c res.1.length hC'
    have hsz' : C.gates.length ≤ t := hsz
    omega


def F_3 : List (List Nat) := enc2 4 4 (rowFun 4 f_3) (List.range 16)

def c_Kw_3 : List Nat := [
0x10000000000000000000000000000000000000000000000000000000000001830800003900000000000000000000c14718006080018180000000181000000180001410000000000000000000301042000be800000001802ff0000002a000376000000005fc000000000007c8dd0003e200000256000000000005fa094000e20000017e1f03debec0017c000000000000000000000000000015a5528000000000000be8000000005ec002f9000000000000000000000006cbe0bd000000000000005ee000000955ec44400000000000000005ea0000fa5427e7b8002f422043c8710d000bcc9f2530004f49e13b27400000000000000000000000000000000000000000000000000003da1fd7925200000000000000bc4000005e0bbc002ee000001288945da9400024f000000002ec06000086000372938000000fc934dc24c2f2000000000000017580049600000000000000db85f5d45e0f6000000000001b65d2ba0000005ce00000000184b98bb9eb5ca385720000006d5719ea000000002e200000085ae12ecb80000005be000001b44945d56f000000000000002726cd24add49091d23245000b709c13748890d6d8000000000000000000000000000000000000000016d0e0000000f4ad9000000d92d83d0000000005ae37c001b1000b58002d506a000d81af0000002980026c00000000000001212d4000000000000002a849800000904001e7000001698000000003ea400004d40000000079800000000b48000002680000000035c000000a95a28fd682cf3ca000d6ace3c8428f19ac000b35662cb5940000000000000000000000000000005920011f2c8000000000000000011e8de0000000023c476b1c000000f88e91ca38000b191bac50008d86e9e23c2780000005880000000046a37000000000000002c30000011a00046600000174584000d58001824ccd51df0004c8000c03528c8d40000000000000000000000000000000000000008c4000000000000000000000000000000001608000000640002e00000000000000000002c02120015f8000000000000057c000000130000bc0000000000000108000af4092bc0380002f05d0000000013106800029000124000000000005cc001de4600006d800000000000001b40015d8110001c835000000144000005743640022f00000000000000000001720908b82322d0002a0000000000015c86900036000000000000000000005c41fab807cadc0000014e000000002e00a91616f1ae41c83105122000001dd1204101896e0b81c438045000ad9158a634ead55a2b35640000000000000000000000000000000000000000000000000000000001589a6000ac0981a5000000002af3b8001570000000015680000040c00102558aac000000004042816d14a23d55000000000520d604800000000000000001a44548a4000003460011400017e238239a234223400000000aa4000002d8000b58000000005f1db0003540000000000000227000000000bd3400000000025e898001da33e00000000000401128003b2000970005504b43785b2d45a4b416700089000223444885100000000000000000000000000000000000000000000000054e7603d8d40000000000033ca990f8000000000012c43c1a00019d54a87433866548000002a307aa890e21b000000002a100000000000540a7c5e16643419400000000000ce0001760000029e4320b4cd9d70000000000000034c460000000014ea9c046a6c0019a0000014d29909e000eb218256594cc9640006607f92a2c600000000000000000000000000000000085c6906e3aa65cb10fe2c20010b1d42525800015f0f4080af0002ba57094127000000000001a24985d15b146568000003a6854cb000428288caa130000014c0fd24a0014b9d209c744002123a04902d00052c564918b94221900b81b02c0600400701a02801005,
0x11423ec0000000000000000000e540000072800000000000000000000000000000000000000000000560000000000000000000000000000726000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a50abb9200000000000000000000000000000000000000000000000000000001a08380000000000000000000001c8800000001c838f0000000000000000067800000000000000000000000000000000000000000000000000000012239ea4d490fa41a0000008b522650908f9240001c71ce520a3d4728d0000000028c516e34000005148308fb8c1f018c00000000000000000000000a0ce512e2dc5389710734e60000000000000000000000000000e1dc3385000e11c1800704000000000000000000000072d4428750ca15059561ee3d87a993702a11c037f506a09bf37d6f8dec0000000000000000394a05052804129fd042076f42e05bb7919ade1bb8000000000000016c9f93ea7c40c724e406216a555bb1c714002dba8104f69e8c900f2a89e5ba19100cdcdb9371000001b836f6dcdb4000006d8038020030000003c80c00202400153072dac0036a000000000006d20000000000000000000000000000006d0000000000000000036700000000000000d9800000000000000006ca00000000000001b2000000000000006c600000000000d89b0800000001b00006be00000000000001af000000001aeb5c00000000000000d6c00000000d69ac800000001ac2786aed59aab540b200000353000000000b42a400000000000000000000009dc0000000000000000000000003520000004f800000000598586a200000151000000001c64ecd400000013c0000000013a15ca80000000f0000000001582200029e0000008a0862c8000001e8000002750000000020523c3cc000000da000000000801080034f000000c820469c000000001e4000000380762c400000000d34000004e89ccc78000000008e8000001041b8cc000000000890000004e0291e20000000004cd300001e05863800000406d2c0034a4e432da49c540400000000000000000000000000000000000000000000000003480000008e271000d1c8d98d0000000000068cd14003443889c0000002349bc000002323c0c6000000135a1918000130258000000000009b0503bd3726d4020000026c00062c003424d645d350001949a4648001340880000000000134116386d0400340000000000b00f099c0020000000000000314220ffb3f000cf8000000002647733d00062533000000000a70ed3fccf0c41fd0d8cecfe14d130994a604a296000640001d83ac751fb000000000000000000000000000000000000000000000000000026467400063b39670000fd0af000000003370000019b14a66a0019a00030e00199b322921dca40000001840000000021c433313f2000000760d651c002630000000033000000000262000cbd970001d20013080015c0cd96800000001960c63f000000000656001300850747080032a652000000000001d4e08000000019400000061819185000001938004bec988a884380c940032412e978a3323000001910c515a00000000188000a280000000000000000000000000000000000000000000000000000003210000012e800000c818f8490e8610a200000000000000000450000003eec780031d30650c619f6000c718d800634c640e9f51069718c0824b60018bb1630400000000000c54fa3140001cd2d0e8626605893112262b0002590000000018062000000258156c3d871121ce00000000000c340000000020586000000c2cbf800614c242a800000000df9be1cc5f8f98960000018430702a6f413800000000a101a00095c728003780000000000000000000,
0x40000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000072c00000000000000000000000014a80000000000000000000000000000000000000000000000000001080fc41e00000000000000000000000000000000000000000000000000000000000000000000000000]

noncomputable def c_K_3 : List Nat := unpack 11 c_Kw_3

def c_P_3 : List Nat := [
0x1512018858fe2124a4839628625100100400ac69968a56424024c8ca91a45c360090d6124868b58f691404a0ba508ecbb0172eaa1dc490798253cb9a712e29b1c18d99763c8b7a4770a5ca5e8f32f29193c93c4ee4ed3a93a4e64e6cea4472a4c66685870c4c25f14e6fc5c65b0f16f45c25911c6f05be580880e24845201300e02087800a68b250980b0de718bdaf4564843ddb3a75ad59d7b57766d65ddb5d790d2ddc35c76cd6dde35e0006bdbbf1e4229140486d22e1ac24c8c2d91ecb486f38c001bb8707105d5438090da3203584990c6863d9680de718003770e0e08b9a710121b46406b093218d047b2ce1bce30006ee1c1c11714d80243698a0d6126441a28f6598379c6000ddc383842de91c31a7d3949ed43a7f5ede1cc80000e09c93a2764f05e5230062165608492220e2e20902621a2d40200401282c0194161c1680380821e0028b8c00006bf8f2118f65dd228090d69b0368c8916356430be63e7d18d2598445720f8b92180188391e21282c85a890e2485c18d99763c9c313097c538520134166aa8c97341a8ca8da3341e36e8fa340de719ddb5d564843ddb3a76cd6c001af21c844bb8094160188695c20e47884a0b216a26119f401001001941a2e3010801a41eb3106acb416b28028c3a68b25968a563c3558b1da6248958822461c168bb0172f2bed0980b21e00003808e3ebe93ca474ee9193aa454e6910ba9692e65a0b89672de59a4cb489149b2411ff8fc6223e187afc52e3d0490d402436a712f6bd0379c6000ddc383796f6dfdc3b94b3a9100310b14241c8f10941706d2b80800800ca090d4fb45c9900701043c00000e3cc3d8b80441483107acc00c4242690723d05d8500800800ca090d4f842ce451735201c0410f0000038f30f6260110520d5966fa0a0590100108300600650486a7b21671c848b4a2e7780380821e0000071e61ec440220b59406908acc41eb2d06aca416b2400212a68b2431a7d3949ed43a734889d522a7748c9e523a7f5ede1cc80000e15fcbcafb3949f03197802e9ecc897701de1cc827f5ec5ed7a0000e05b8b81722e89c93a2764f1c7d7d0172ea5a4b99682e259cb79668f4124350090da9c6ce2f92ee038bca79e3c014bdaf40de718003770e0e53a9af90c69e49e2772769d49d2732729f53d27b323c7802a7f5ec003a9d9c5f2841588cd55ea2156b8a556e2554b8854ee1cd738b56ad57ddb3af0e640002b2420dbbc39900009fd7b36df0e6400017b5e8db3c39900001bce301535216cd392034a3e0d191f95c0945200c1422244f83fb84bf6dfafb55884155af9552bd953af455edd0d580f56227cd680ae3c01559b7535e71ba9190362d51d5a77146d4dddb5d76cd6d5ab55001e1cc801534e1c0d28f834647e570251480304f8551420dcd4b86b8abfedd2f935e718d680a35603f8f005ea464153af4552bd8d8b547569dc51b53778d79d9b59f76ce800787556be40a9a50de68c8fcae04a2900609f0aa284201a970a69dc1dc55fd6d97b1af38c6b4051ab01fc7802f52320a9d7a1b16a8ead3b8a36a6ef1af3af6afeed9d000f0eaa57b02595e1105200c3440544f83f14226cd4b8434ee08d2b81b7ebeada2f435e718d680a35603f8f005ea4641d5a77146d4cd8b5476cd6dd6b56f76ce80078754ebd1b4e28696001e434b6d18a1a580078cd89b3e28696001e13616cd8a1a5800780d81b2e28696001df35f6c98a1a5800778d79b1e28696001ddb5d6c58a1a5800770d71b0628696001db35b6bd8a1a580076ad69aee28696001d9b596b78a1a5800762d61ad628696001d7b576b18a1a580075ad593be28696001d5a776e5eed9d00056ad55b8fbb674000d8b546e1eed9d000146d4db57bb6740031434b6a9889a9b0e379895aa806070d092ee276adc780283a0f0dd99d6294efd48c806e6d6ea9a5f866e6289b7e1b6af875ace1f6b9885afe2b6c2003ddb3a,
0x148a4d921a434829091fada00092196d683e6018848d121674c868b920e5661504884c50a0f0ab0004398db2364e00cf891690c89dc102469c042df03f9741044f00c14a2295921076cd6c51b53000281580712f26b4f80172f2828bab7e2e6df4b8b7b2dede8bdaf4f0e640001760e09ccf78172ea5a4b99682e259cb79668f47ec360090d652ebf9dd2f2918bdaf40de7180017661c1c1bbb424f09d93a2723dc18d3dadc4fa6c93faf6000c39a12784ec9d13957f3ba6edb08bf560228d6015356a40d499334e480d28f834647e66858362d51e434b0006b9532a8554ab1575d114a68c048714d21ac2486d19521c46c7b0b526052b1b156c3c0cb2c288008c553459284c05c1317107cacc302c41bce3000e3c41dbbb82708de5bdb942ee6280d21118083c9951604c8351280400882caa0094481c4fe47a0dcc38c500701084c05c1317108068000e3c41dbbb82708de5bdb942ee008c52658f83fc38009620254368ca0080124c0a50d612404814658a263d85a00e022098b8828164379c6001c7883b776f2e50bb80261c628f85c03e2ac0453843146b00ac88346d44ee9ab462c718a30f04ccb06180400800d2c9a90b668c221a72406947c4cd0b12b8128a40182852ad2847745c60210034d3cdb31b17c27c1faab3deaa4f720d46c83cf9d8b4d121c645bf04801c0453459284c05c131710609241c32b080684242ba6bd3e00923cac9081b16a8f21a5bab4ee28da9bb66b60038f1074145dd3e86d704320be355578ac0451ac02a6acb6dc4600e208bc8c200c3c0cb20633304a79a30886a42dcae04a6c5aa2b2420ead3bbbc6bc0020942535c5dc36d2914a690d30034b2054d68103561c4d489134e29cd28a63462425d06c97e10a5b83a9660da58828362d51db35b776d75d9b5975ed5dd6b560006badf31a69c2852a8f39787745200c358054d596d1420acd485b34e1c0d286f346111dc35c146d4cd8b547569dc001ae13cc39a8caf3ba7c15808a6a2774d60153565b4d184435264cd392034a3e25e8f395c0945200c1429cedc17a6f821e40226628c2d8781955a95401004b807c402980708966911e0a38b09549ee5567bc4f83fb7e0918d8be90e320d8b54770d71d5a77146d4dd8b58564841db35b00001a094198426b8041770dae0906a363e0ac0453513ba6b00a9ab2da68c221a932669c901a51f12f479cae04a290060a131eab52adbc2f7700f8b8022ae10c5484551220d1b1861ec3c0cb1c3e6008020053014911b5223c348161aa93dcaacf789f07f6fc1231b17d21c641b16a8ee1ae3ab4ee28da9bb56b4ac9083b66b60000341283b084d70082ee1b5c120f3e6010019f300a6018e9a36362fa4498a90e320360090d69f292236a447850701a41a89505954012890bb0172f29193c93c4ee4ed3a93a4e64e6cea442eaa1cb7a472e69c4b8a6c422915ca93171241dc313070a5c9c18d96fc5c5bd1706f05bdbb1dc0e24866685898253e5f14e97a3ce5d8f296c3c65911c9602225702514804c0380842602e098b8840340379c62f6bd1e434b778d79ddb5d770d71db35b766d65d7b5775ad59d5a77f76ce959210001c78839af4f8b300282662c7698705a9047fe3d049a2e4c80071e824dddbf9774148310786b4f8b2c028266248958705a8fc6223d0490d402436a59a2e6a4038080de718003770e0dedc13842efc7a0942101082906a2500800cf9805300c74d1b1b17d224c5487191488f0524588001c13842ee01a1080841a1b52c8090d661c368c88fa892430be6226f98d2598281660f9590de718000706f2e08bb9070128900d20f4fa8353e20b4f684c05800e3c84086a7b40a8380d009028834e420b38f04cac2130160038f21061c42d7e804006510048148604a60992200e020028c3a68b250980b001c798732c212bec020032880240a4302c504c5c00701001461d3459284c05800e3cc3996107,
0x12729f51059d488e5498b8f580e2d5eb86260e0c6cb80572df8b8b7c570de8b83782dedd8ee4cd0b131da8cc369f2f8a74bb1e52e1a74b61e32d1a64b22392c0444ae04a1c4908a4026ac466bc8696f09b0bbe6beeedaebb66b6ed5ad3b36b2ec5ac3af6aeeb5ab3ab4efeed9d2b242000187f52686d80d61af24201c9e87a27e4aca08bb2761922f3398b4cce2932d6b67b1aba5069e6dacba70b269bac5a680d802435a200780041c8ea8c887c1b8c428675623a17076008a28030de718000706f2df5c0b8270ee29c77524fad8187b4344001ca083c27e66c9e8d227613a2bb308a2cb226b28892c99a924c698ba1a42e2688926c726db10d02c233eb00cec003796fae05c39444fa5081e86b44001ca0a2227e8849ea2027687c001442851910f81534e174d285c3521a4d185098010e5d04113c03050a3b3560c257a2435e04d8705a362d51de35e76cd6c51b53f76ce959210000d0cbbc7b35829112015352244d38a734a298d189097e10a5b83a9660da58828362d51ddb5d766d65d7b5775ad58001ac35c6a850a3b2715fd3227c0c61a804a7b2aa9ccc92751e89dc7aa791ec1b44ba7f5ec1bce3787320001a19778f6dd8382362715fd3227c0c61a804a7b2aa1c48b48617c1b44bb82048c6838b7703d6f81fcba0836ccc689e0186a80a8a10566a42d9a70e0694379a30889ccc92751e89dc7aa791ec6bc09a7f5ec1bce3787320ac9083b66b6ead3b8a36a66c5aa7bb674001a19778f66b0524af448059239c948aa0121a094829fd1fa0828401c1eb232824a89f96427a6609d96328a00d2480d000d0fa944742e01ca092a27e590a1a1727a6609d96388c5141c00106ec86a59ee076008a280349203400752078d0d871fc02c91d66a453c690c84a413c48fcd5800490c3aa59ee00e50d0b93d330000a230e2804f89d447326890a092a27e5909d96389cca6230c406c0041c8ebad07cd8b8bd658698bb0172ea118b98d42e2678b792d90c9a641b3f8fecf63ea65706bf1bf2546f4bddbc2f5930d2adf8e1b744fedb179b68440bcaa772a959b08bf69eae9a522d68cadda222b68440c1e9ce56022ae89a335e486668589763ca5b0f19644725808895c09452193492034a2803076009579cbea6028d60f88f67f15390c5524355590e55a43ed901e2f6bd159210790d2ddb35b766d65d7b5775ad59d5a77f76ce8001aa6ee1c47c12061e1b93c8f64ee3d53a8f44e6648bb0172ea5b0b79a22e6684b89a091a62e44a0090e459c40207086e5c102468623cbc9f0b88156e0204b7c0fe5798d5627304f00c1420763d9fc3583e2d901ef0e640bdaf4564841de35e770d71db35b7569dfddb3a146d4c001aa6ee1c45219300c434cb90b1fd0c4a20020084257d90751201461b2d14b265013941c97405989e018294451ac1f00247c8700121b4fdc7b0b41aca59763dd5fceeab13da43c0053459284c05f1f07001cde0a103b6c80f2b2420f21a58a36a61bce33ab4ee000d530e6ee9e13b2744e4d089001534e174d285c3521a4d185098010e5d04135e04c4f00c14a3e05081d362d51de35e76cd6fddb3a56484051b537569dc001aab661c4d60f802a6a4c99a72406947c1a323e6bc90aa7218aa486aab21cab4879b16a8000d55b30e26b0528f802a6ad481a932669c901a51f068c8f9af242291129ad3e05e00b97551e5cd4717151a5bd460703ddd4c02f1f07001cde2a7218aa486aab21cab487aaf5e62840eab13db6c80f1b16a85ed7a2b2420ead3b80061cddd3c2764e89c9a11763dc01ca0a2227e8849ea2027687ca1a238ca3a41b0010723aeb41f36c2ad5961a7932808d5015728390d385d34a170d4869346142e80b399854660043974104d781313c0301d80228a00d2480d07aa44d8b54564841e434b778d79db35bf76ce851b53001d48500712f26b05222500e50d4e93d334000a23162744f8a044f44805923adb,
0x16215355421f2866723294a8b251c001446aad859083d54e87ca199c8ca52a2c9470787f18786e8f68d99004f2ec05cbca682e6290b888e0e2458ba8462de2324604a90c085bb81e6c06a1c40206a8045c1024b6663666151b8815660043b7c0fc4f00c68440c5082b28a00fa980a2f6bd1592107569dde434b778d79db35b146d4c000a435a1ae57a3627cac0453422066b00a9ab2826bcee1a90b669c381a50de68c224ae04b6cd299b16a8ead3bab2420001bb0a53b802003141e3e03c000a53565040b9731485d42316f2cf230251712d121810b8a0bee20103820497184e5c40ab6f81f9794d05ed7a2b2420ef9afbbc6bced9ad8002ec1c035b786f427d509668f41acbca91000dd8bb03d0e2a44039416f24fdbc13d6ee51401800ea45089d23f52401ca0a1c27ea2e2c947078a249ea880721d6ad135076008a28034868c4007522844e9203556a49154506627c01e2c0852829f81b001076008a2803001d48a113a6aa9141c13c078a240083710a0f5454590ca0001d2406aa0e09ea880020e43003d5151643293c00e4fd1883710c50503d5d35e0ec01145006003a9142274901aab524868c4fc03c16f15d50800ea4d492193f46201c9eb8e2828189f8b628a00c9d8ce2869ffa9805001c7884a0f48c904b68090d61283687791a292410d40de7180037e7121c0b99690121ac2506d1db2344747e33c1bce30006f4e24381712d0024358ef0da3b247aaa8f84b4379c6000de1c58702de59c0b9752d25ccb41712ce5bcb317b5e8000bb1788f65980310d32e42c7f431288008021095f641d4480518643c0053459284c05f1f0700000330e010cb0a201a42230107acca2c50506acb416b280100400a30d96a3162c8b1892b66203598716d012a4a6685896c3c65911c96022257025a68b250980be3e0e1e434b766d65d7b5775ad59d5a77000018d58a5282054d191f352418d390534a4105200c96088050a3b13e71553b0135ea20d69cbb92c09570622869ffa9805e3e0e003943362d5051b53780d83ddb3a000c91231764f46a88f8090d670c3689792276e3d06e0de7180030f0e0dd9c6b242eea753a89e0193155f0a5524f01b00a36a600004b241406ad4001648aa0121a094829fd1fa084920340075248c50d3f8172f24b0b9aaf2e2aacba96c2deaa63d06b926d1e47a6f91a62cbb8f92f6bd000009684dd9c4b8b71e1c5480090d670c3689792276e3d06e2ec1893da6955e72cd6220356990d781314a220379c6f76ce95921075ad580030f9605092337671bc79920704fa02435b430da532caaefafc920379c6000c3dbb38d6481c13da6948c9e54327750a9d542273415e1cc80000e05e53400c1429c84f8419681a25d810690701a783206c0041c8838a61922608b8901389d0072828189f8b627a332a82d1076008a2803ea602851b53762d61db35b000290d6b442840f1209e302c914f1a43212904f10004909191f54b3c4059238a848a78d219094827891f9aba9a452a51450700041e94a8c887ca19d506e31223a1768a0a41d80228a00d2480dea6028d6220356990d781314a22159210f76ce9d6b56000c3e583116c2d0d328b50126f50827b82a8448600621696484a220067c483a2164c0b59102e6383698d07198c15e610569784765d04113c0308780000e0205082b6225bb8f80f95c0c052888784d85df35f770d71db35b146d4dd5a7775ad580030f9606ad320c042006a8b02641e814020040126f5069c841671e0a9cf8265600380842602c0030fe3cc400110b4b2069088c041e4ca8b02641a184020040126f5058b482a48e0992200e0210980b000c3f8f3100044251100401260402895006066100d0828166098b8000c3d8800663a41d1081534e174d285c3521a6600439741044f00c1428ecd189014a220d8b54778d79db35b146d4dd6b560006b0d74b0354881231781ee9e49e2772769d49d273,
0x10ba6942e1a90d268c285d016730021cba08201c0471f01cac9083af6ae1bce31b16a8f21a5bbc6bced9ad8003586b8bb808b3905e1207013e5c40609f1662840edd13776c89f0a36a6f21a5bab4ee001b00a4686ac4b800c13e6285081d6365bed901e004011bb14c00a5c4360090d6711ca1700e27353da52afc4e2ce93d35e04c5291c21a539889212f28aa4c0a568425a239930780041b8e98c8844a28030723aeb41f3658510048148262e08780061e56003808e3e0392480dea61e01d8c7146d4dd5a77564840379c6f76ce8001ac6c05dc8427d24264ca092a27658c0014461d11cc996427c64c0030e2745122394032688ca121f00051196c6442264ca092a88c2589db8c27ea2c0014461cd092123e07a6f40a9a70ba6942e1ab0e26a4349a30a130021cba0826c5aa3bc6bced9ad8003586b98d09f314054d385d34a170d1850356144d489198010e5d04197e2c44f00cb8414c5083770c09edd02a91428dbf07763c206410bda4c1ed8b0e6420bf60d0a12140188385982a254d781321e0008694ee3e038d8b54778d79db35b776d7451b53564841d9b59f76ce8001ac1485dd873102101b40297100c42c509070b306c7341512a010020032dec689131708a6a91dcb70742800606a01227c5986d195744721af02726052b2c2880240a41317043c00007010434a771f01cecdac8a36a61bce33c8696ac9087bb674000d60a42eec39881080e0e50b82fd214019088dc20e5669111283c2ac87800001c798710c210c6c0196f048e0c10dbe0d921c46cbb0e2ac9083b66b6000bb86b1426ad8d1221704249100021d04c5c0303548ee5782b1400304f8b3ba2391ca958b3a4f53e0634f65564c9a60e23e5968ac0100100289586058a0a05920c0188694e216964018198262e084930622484bc92c6868923d06e35e04c5291c4e66493a8f44ee3d53c8f600e02087800e3e039d5a77146d4de434b5648413faf6f0e643ddb3a0006b1b017761e5600486d6921ad0086f38c00038498b38e54ac0b50126f50827b82a8440071e620434a700621aa548595820e2e00010e21104c5c01900488a09922001c7987b102124c0e206a0136749e86d1d89f07b871316de44a2b1376e50723880416d4785d01677102a89e0182841448c2012c154b205571f07ff530f00ec639af0262948e06f38cac9083ad6acf21a5bbc6bc28da9fbb674000d63602ee5e188921008024fa8030330940fc132444200310b56ac3957805186cb452b212012646548d22e1b00486b2424353dd3459284522a1301643c0000701041cc571f5f45d80ba792789dc9da752749cc9c97550e5bd239734e25c53659d488e5498b8920ee14b93831b2df8b8b86260de8b83782de5e5341ae02a1c47c1a90b669c381a50de68c223763b86aca0ccd0b1304a7cbe29d2f479cbb1e52d878cb22392c0444ae04a1bce317b5e86c5aa3c8696ef1af3bb6baee1ae3b66b6ecdacbaf6aeeb5ab3ab4ee000d636014a470020093ea00c0cc250f304cac00000cc800230f216ad4031095f642d7e90f0004353d800e3c4190832c61cabc90b42364c382d57e2971e824a7c1eeac466f530f00ec6397602e5cd389794d05c5363831b32ec7916f48ee14b94bd1e65d543b8920e6b80a9a308869c381a90b669437cae04b304a78711f06aca0b763b85ed7a3bc6bc6c5aa3ab4eeee1ae3b66b7eed9d000358d805286b242054d581b346142600439741044f00c1420a0d490634e414d2904960aa4d7813362d51de35e76cd6c51b5375ad5bddb3a56484000311358c80522ab5e56752227c1eee5498b7e2e2e189837a2e0de0b7ab119a5e5341ae02a1c47c1a90b669c381a50de68c223763b86aca0ccd0b12f8a74b61e32c88e4b01112b812fbb6746c5aa3c8696eedaebb36b2ebdabbad6acead3b800ea46b1b08a5554880d596e000c44d61ae960aa40b2475a09151f0004908f920242,
0x12e1744ddab01ee5e49c27d2426bc098a5239d4c3c03b18ef21a5bab4ee28da9fbb674ac908000358d806380106e3a41c8eb07a25a32211ad07ce2399365869d8783028a00d2480dea61e01d8c7000d81a14ae99a6ac9ca460e2e353ca864eea153aa844e682bc39900009f0bc93828f160ce35405e50803d900984f50dc8d149158fc17202ed4c3e97504763c4d48b04e5054e13f5364ed4d3870a712993dc31625bccfb472152f828c8110f60c4c1712d0c7840b7d2f4dec1ad260f76e4c75b71968400d4b41af2c81ea0f1b6c50403120a947c88a0d0c20100200915482c5a41b3290607e41609a4209e31708b2dc585ba054df89d06c0125e5340712720f0008371d20e475c644235a0f98033e284c0590f00001c0432c34ec9816b2205cc800df1f01e1ace21aa02ae507238e0fee20101a70ba6942e3820486a4349a30a0c68c55d0167330a8dca1653182bcc20ad7102acc00876f81fcba082278060a12716749e94500692406f530f00ec639af0262948e1772425ed7a2b2420eedaebb16b0ebdabbb36b21bce31b16a8f21a5bc26c2ef9afbbc6bced9ad8a36a7eed9d000358d813e92100c42cad10d42641d0941f0e50685500827843c00000637c799380262c4209e0b54209ec8600620e4ed078db2162868f9118363980200400e02087800000c6f8f327004c588400827806906a3d4223729725ca44c49059548561b60f95942602c0031be3cc9c0400541c41c9d8172ea118b893b2de232430c9b16179a7b2e8a44ea2732a696306c38af2e65a4bca682f6bd0001442ec9f58db83712e3d9083d0e01b5bf13a00e4fceb94333917d31c5928ed683f35405f6588dd9009924c97c8d11c4eceb13d3345050c0002889f5c4b8f6420f436c4f2e24ec0394353e4fcb293b3ac4f4cd141430000a231b89f1489d0172eaa3cb9a8e2e2a34b7a8c2f2897a987807631c5291c2ee485399394ea4e93b93b4f24f2ce93d1424e0bdaf40006b1b027d0e24e40310b142424269070b306c734170a90544a80400800c9c03c0020dc748391d719108d683e6cb0a200902904c5c10f000434a70071cac3d3271f01ec5c22b1307ac45549aa4772dc1d4b306d2c41414500692406f530f00ec639af0262948e177242ecdacbaf6aeeb5ab2b2421eed9d000358d813e8a127005cb892f2e64064918c91c3bdc707f71417ee509eb8c2766382d9860b99384864650a1586d84e57c830062161e61201c64006e6003bb8a081c49712ea118b788c90c085c1024b7c1b25d8716365bc849586f60d6db8406fe0aadd83721e0038f80f2f29a0350090da532bf13868425a2399361e992588280e2a45bb81eb66074bdaf4564841e136177cd7dde35e76cd6dd5a770de719d6b56766d65d7b57000510bb27d1426ac8603d0064e00b9732d25c4b41794d05bc4617508c5ed7a0002ecde9bf07090ee24b8807286a889ea1b8ac7e1a987db1e3ba4502327e75ca0a1c276a8cba0178be98e2c9472de691ad07e6a80be4918cb2c46ac804b2e65a4b896871c1fdc4020b9427ae203b98e0b66081b64e1219081c8563461281f6f60d6db8406fe0aadd83763e1465f84270e14ee18892f29a0350090da532bf13868425a2399361e992588280e2a45bb81eb66074bdaf4564841e1361778d79d5a770de719d6b56776d75d9b5975ed5c001442ec9f4509ab07a00c849580417101db890953040dc8d09ec840e0020081a8048050a81b4a631307addc0f1aa4772cc1b5b303a2800609f2e21c4e6c2503f05826a7b4a442090d7e2716749ea7c1eeac4b834212d11cc983c0020dc74c644225e5150391d726052d683e6cb0a200902904c5c30f2b043c00007011c7c0714500692406f530f00ec639af0262948e2b2420ef1af06f38cebdabbab4ee28da9fbb674000d63602ee4841adb7196de876cb207b1f8973120a8010020030381b004b200361ace21aa02ae50721a7,
0x12e0018858a12121348385983639a0b85482a2540010e620c498b10c00a5602a41609a0100210827800cf8b2605ac881731a4ab3184f4c213b6fc70dcb1c771ca034f064d6c573570ec0d80083910717c69c5b0cf14c3244809c6bc6683b00401c043452216d44db1307b2cc1b31708b2dc1d00902904c5c10f001c7c0783d12d11cc9b0f0612bc15945007d4c4fb4327d6cc0ebc26c2ef9afbab4eeecdacbaf6aeeb5ab7bb674001589ab1424eca0006216834848ce274560a1a7f48e5c1059aa20e1668c9f282a254020040120508694e61e99188aa996251c1c00106e4f4019f107aa9dad0e364c0b5ab1406440b9aa17c64006da70e163462ae50b298c15ee309c98415ae205598010edf03f6c031cd78cd076008a2803ea627c038088262e087800e3e03cd511c784d85df35f778d79db35bf76ce8001ac56227ca393f694212dd8b0aa41f25b04562c4f08484d82e151899700067c59302d98c15d9102e98415887800e3e03dd9b5977cd7de1361000ac4d589f6360e402a472e05e5a3185b6e32ea71339640f5d7b57000ac4d589f07291d8997007ac482a4b319705826db62f24200334606242c67c4a0444f00393f2b0504ac9450060e00083727ad6871dca164d58a05c6138d3870dbe07e0ec010040080240a30f4c92c4a3c1317000cf8b2605b3182bb2205d3082b10f00001c0471f01e8fd4975313eebdabbbe6bef09b0bb66b6001589ab13ec6c1e10c20c8289d14248c5603da1003549c40a0f1b683430b1f0a347c889082792fc58b1708b708dd4b7160d49455ba27e9100b34a07290c5ba4116d1381624901a84c05b542f97102a8380020dc9eb5a1c7728593562817184e34e1c36f81f83b00401002009028c3d324b128f04c5c0033e2c9816cc60aec88174c20ac43c00007011c7c07a3f525d4c4fbbb6baecdacbbe6bef09b0bb66b6ef1af0005626ac4fb1b0788289d14248c4fcac00620e3408595a21228a1098183e1c80415821aa4c9f00727a51ca09592866649d84e48e2a11f9e489220ea691468a442da8f0620358a280321e0038f80f63836a5e11d0700041b93d6b438ee50b26ac502e309c69c386df03f07600ba989f75ad59db35b77cd7de1361770d70002b135627d8d83c96251c031071a04245142130307c39008008014a390b19e434ab007010c706d4bc23a00cf8b2605b3182bb2205d3082b10f001c7c07a471515348a14333312441b452216d4783101aceb5ab3be6bef09b0bb86b8001589ab13ec6c1ccb127a51c0b2454fc90d03a4140c92406800ea40f11f2462825643da1003549c40a0f1b683430a0b168c7c28d1f2224209e4bf162c5c22dc23752dc583525156e89fa4402cd281ca4316e9045b44e05892406a13016d50be5c40aa8fcf22471515348a13b09c50cccc491060e00083727ad6871dca164d58a05c6138d3870dbe07e0ec0175313ed14885b51e0c406b00400800cf8b2605b3182bb2205d3082b10f00001c0471f01eeedaebb36b2ef9afbc26c2eb5ab3b66b6ef1af0005626ac4fb1b0792c40413f2b0018839242121360c88082e1518a8d76260f65a98e96632edc2f8b6c5e5a407468c0c4858cf21a55a260d289408887800e3e03d238a8a9a450a199989220da2910b6a3c1880d6762d61d7b5775ad58002b135627c1ccb100a4f4a39c928401d230162822ec9e87a27e4ac9d8674827a1219b048a2491fa408a40ca2f0ae8b41dab11f9abc522ab0ad28a00d2480d001d49a7b576b60f01b93d0992344706c0125c00b86b0965dc7a9755065cd415913701bce317b5e9e1cc80007125e03816e4ee4e80b9771e85d5bf9735025c5be17b5e9e1cc80002f01c0b72752727bcbb992f0e640000704e6485184ca4ec6880a89e0186a4831a720a694820a14772c1101af19a2955575313ed8063bc66c46c5aa0a36a7eed9d000358ac4d511c4766ac9cccc6a52bc158a001827c59b43,
0x163651c25d9105ee20103550c17101dd5d0693040db210390940f9082dec68b816f2d45cc6a48538520d3306a0121c48e06d15e9ecf558836b61860b4c18ad281cc590cd140cdc4e0584f80394128e4f488145007d4c02f1f01ec3c184af056c5c22cb7074dfc155bb06ee04bddbd31e5e49c37703d6cc0eab2420ef1af06f38cead3bbb56b4ecdac8003569f4a113a072285a110c00691c8806d8541208300664c0b48587921207e6309e848072e587f64006dc798c9800ee4992fb8a080b80177125c4ba84690c085c1024b7c1b0bb9229761c487800e3e03dbd835b6e101bf82ab760dde1361564841de35e2f6bd1db35b766d65d7b570006ac5090c0065e03806b2e45b98d17013362c2f382048d3c745be0d955c54cbb0e2c6cb79092801a8048712381b44d27b4976383eb520d51581e453177c7c07b0f0612bc15b7703d6cc0eb1f0a32fc213870a770c44ab2420ed9ad86f38ceedaebab4ee000d5a7d072284860032f091ca094702e5bcd217709f248c648c0945ccb49712d0e383fb880417284f5c407731c16cc1036c9c243210390ac68c2503edec1adb7080dfc155bb06e5d411c8b1dc1a8048712389ed25b1f0a32fc2137703d6cc0e86d134e1c29dc31125ed7a2b2420f09b0bbc6bceedae86f38cead3bbb36b2ebdab80035628401978b1e424a006b8f64b0381caf0e6400027d6ecd08bc9382585e08e47a0d61c00486b09764417b88040d54305c40775741a4c1036c840e42503e420b7a7b5bec688806d1316088534606316432c4a045c7c07b0f0612bc15b7703d6cc0eb1307b2cc1b37b06b6dc2006f38cac9083bc6bcebdabbab4ee000d5a7d072285a110c00691c9e91044e5e08e48722c1c08827b2eee08125be0d92ec38b7703d6cc0ed8a36cd3930452432ac9083b66b6ead3b8003569f41c8a121800d2393d6344400310b0f2424689070db0900e42a090c800db261bf3001dd6218d7141035a0fce24b8d96235218109772441a80490f001c7c07b7f0556ec1bc5f0f41b44c582214d1818c4a044dec1adb7080e08125be0d92ec38b8e0ff7288827b2ef628db34e4c11490cbbc6bcac90806f38ced9adbaf6aeecdac8003569f41c8a121800d2393d6341c0881662ee7363d06b000dd93d1780e2470b31795585dce6c7a0d723d378700121ac2586d4e164417d963d8e282fb880417184eb550c17101dcc305d5741a4c1036c8ca132103909ce9c250f24280335a670424689070db5896cc2a090c9816b8f60b3184f10f001c7c07b7703d6cc0ec590cad599945a43a1bce32b2420ef9afbbc6bcf09b0bab4ee000d5a7d0722848600348e4f53d5ca2203dcbc93856227c001acea49f0719c948c9fc0075207850c709c948c058a10072820f1229354864d09f82c4826b49e82247e7922b86aab61d6a988489e0e6a79858960c6a69140700041b8e1004010029582765001e89621a5380481488e64da99ba6964fd8b84568e5e58983d68a44188aa96864f987830b86226dd83796e0eadb8409660dada89b9620a2d981d95e0ac5000c13e51e098b821e00003808e3e03cd511c14aaa92480d28a00c1d80235e337a989f6c031dddb5d766d65d7b5775ad59d5a77146d4fddb3a0006b15889f02c90c5ba4116c4f80393d19e428031070db0a82432605b3184f5cb1c6d6cbe2471529144923f48050d4f14117755856c52064d3870dbe0d92ec38b1b2de424b824901a43c0071f01e0f44b447326c3c184af05651401f5313ed0c9f5b303a4eca03c26c2ed9adbab4ee001589ab142430018371c22dd2101627c01d209e827a1eab11f98bc2b8a2803492034007520784e81b9402848f9222466b65f00b2455148fd6c14354891c1a24335e904d75623f316042d5c10cd6871b542f97284f5c407731c16cc1036c9c243210390ac68c2503e92406f5313ed4cdd5c31124eca03c26c2ef1af3bb6ba001589ab14200c1b909,
0x169611da983368e0f9a28299620a25983696e0ea5f842776d75d9b5975ed5dd6b56000284a20392846b4e381035862a5d04176cd6c0031a35cd384f9c40182850189f0ad2e1174c305c294a08a36a6ed5ad3be6be001913193566ec6f55e30c9186745b0ce4e8880380020dcce356126d5017d922316402583b004e282fdc613b30c1727c1c650c70f5300aac9083be6be0038f1ab212285c4b223580f1a906b3742ea288c52744401c00106e671aa02f6ac24ec804cb244664684f91e408bb0172ea08da69b591609ec4a67076009c097bb7a63dc3853b862253e0e3286384b79676f2252da89b71417ee309d9860b8b89686f60d6db8402e65a5c4020b880edbf82ab760dc5000c13e10e6081b14a504bdaf4564841d9b59146d4dde35e75ed5ddf35f75ad59ddb5d76ad6800752356c81911ac0785e1a90700da6d94524402c4ec33a4135c91c6f2433608fd6ac5a0ed5704355e29092406800ea4c88a13526aed541b99c0182841b09f0872c81ecc1036c482a321333058269083008443d809104434ae52710308d2d0a528228da9baf6aeef1af000e3c6ad8f0053000188395421671d0501a41a6010799c21e0010980b001c78d58052180210810830015c4f00c98e0b45083664e4ee5903d20c0198d180624c20859c8a447828d23221e0005294141e671e1361146d4dd7b57001c78d58052180208420d30015a6182e13c031919f61420ea1395f96c1148300662c44485a05a563768f0db21e0005294177cd7c51b53766d640071e3560148600821083cce23a41c06a9431b41a185058b484a07d0980b001c79908050108408499927ad683f356126d382f5962356488c58a132003a927d706e2dc783c06e1acc90172ee2f4b888e2ea118b788c90699a4604a90c084350090da2bdc1024b7c0fcbca682e65a5c4020b88154bdaf40de71959210778d79db35b00027d8b8706fd61cbc81a41e36d0887ba3e4469388141a184020040122a9058b48366508413c00e0210980b001c798db27004c798b16d00c41c9210909b064404170a80100200928ec546bcb531d6e0bd37c313610da31307ad203a4b319642c6790d2ad130695b606a4f003b7a2da504ac80701051401a3f52450c70f5300ac706d4bc23a00cf8b2605b3182bb2205d3082b10f001c7c0793f05913c1cb4b18361c57bb16b0ac9083af6aeef9afbc26c2ee1ae0003569f41e13a07227d8d86d6fc918a380620e340848a28426060f8720004398db1d2184280494702e5d4b616f3445dc5f1733425c4d048d3172250048722c5e512f5300bc7c07b1a3146bc09b820496f81fb84373701023880417102a89e018294a097b5e8ac9083bc6bc28da9bb86b8ed9adfbb674000d61ab1401c45f1662ee16a3d06b0e051c3696d282565239102f24e00100400a5608694e6867f0048146fe0a98b8456f60d58983d622aa5bb81e61e0c2dd83796e0eadb8409660da58828b660765782b00e020d781314a506098b821e000a28034f838d1fa92286387a9805e3e03d59210766d65d7b5775ad59d5a77f76ce8001ac3560f09d039142440afc262844180332205c42c3c90903f3084ec2403971c2fb20036e2c77cc007723c80dc50405c8b83892e25bc464860425dc9106a012e08125be0d92ec38b1b28e43c0071f01edec1adb7080dfc155bb06eef9afab2420ef1af06f38ced9adbb36b2ebdab8003569f4a113a072284860032f09183607028e01c9f82c27a08a278398960c5a58c168e42ac38afb06260001444fa5089d0396f4df8a006d2da024368af0d612ec30c1b220bda50846aa8c6a91347100812101648a4d6e203b4825b6ad87598206d0701a6a61f59081c422372c794041a185058b484a07e911122105bd0980b4920351fa92ea6015bf82ab760dc0481461e0c25782b8262e087800e3e03c379c6564841de35e7569ddd9b590006ad3e9422740e45090c0065e123070,
0x16a7eed9d000005658d60a49624bc0310d2bc41c6810b2b442451425185084c0c1f0e40018db1d642438048d028d568294560789180b14000e9154513d0ca90cd7a4135c8fd4913f25716042d5c10c4ec9c45a0ec0d80083936cd24da585312df4bd5b931d2d06bb141010607e108278c5c22cb7160d5849b5405f6e8155922336402637e2d323c80c8d1485c80b97125e5bcd21771465d411b530fb2488dc8b04f63c4d06c0121ac8d3870a6e383fb2605ae282fb880405e5345c3162c68c55ca1653182bdc61397102a87117c278060a10852f828b1e3000100200902904c5c10f000c3d3271f01e01c729aa440c455483b00451401a4901ad6cf627c1c66bc098a5554d80639431c2ac9083b16b0ecdac97b5e81bce33bb6baf09b0bbe6beef1af0a36a7eed9d000005658d67520792c0d2007282a989f9d727a3489d88b8becde26874000511ad1426900e4db0172e6404b892f2de690bb8a32ea08e4711992446e458270d80243589970e14dc707f71417dc10242f29a2e18b1b942cae309cb7c0fc388be13c0305084297c1458f18000801001938b2e1fac9893b16179ad8ae6ae1d9a78324f838e298648b619e2f8d300e39588aa9012052098b821e0038f80f61e990d522035e04c52aaa6c031cbdaf40de71959210776d75e136177cd7ddb35b146d4fddb3a0006b3a903c2772c01b9380873040d89e018c840e0a13910940f9082706a9101af0262955536018ed3c194530c8d4d3145743565c3f35b15d17c69a7c1c6ef1af0a36a6ac9087bb674000d67520784ee580370064e0b31770b51e835870394e383fdca13d31c16b270910ac3690600c42cdb06b1325e49c38a0bee08123870a6dfc1537b06ade44a37703d7184edbe4ab70c44dbb06f6dc205b51376cc0ecc305c2800632328427cc5427392c6cb790f000434a771f01ec4554b433f8c3d321aa4406bc098a5554d8063d8b0bc9f071ab2420f09b0bbe6beeedaebb36b2ebdabbad6acead3b8a36a7eed9d000359d481e4b069cd4acb0032104e00b97734a5d41197133c5cc6a49223722c13c7f1db20c3b96f2ce1b00497b5e81bce3000b2cde1bd37e70ce2cbc06a64ce3c381ca36c1b0048712389ed78b2663f4b9643210388417ec2a42d0943cf1f01e5e49c3433f8c3d321aa4406bc098a5554d8063a7c1c61bce32b2421eed9d000359d481e4b06a565801b226ec1a8859b600c42ce99072be0008710c21109ce49712ee8a6430c99109ac36009b1aba9c21b90e2471a8a61b809d13daecab29065e8da644c718eb13a548f292ac5420069079e170409291b10b7c9558d9c80d612dc4020b220bee203b6aa21a6081baba0d19081c48c339068614162d21312884a07e0f0a22863850980b6a698a2ba1ab16179a78328a6192c98936ae1da2d8676f60d6db8406fe0aadd8372f24e1bb81eb66075a19fc4f838c0100400a5618983d9660d88694e62e1165b83a012052098b821e0038f80f61e990d522000e39588aa935e04c52aaa6c031c379c6564841dc35c778d7bddb3a766d65d7b577569dc001acea40f09dcb006e284849c8304c88db52b1ba1b004a0e0341c48e2111b89ed74d2222484c05f1f01e1bce3000359d481e1ab6a5629bb178006829063200d4c6ce42a8486b3d20ace0009218823ea9a6e8dd388040c8cc15c40774ac6ecc1036d4c3ea0e034c840e2111b963ca020d0c282c5a42503f488891082dec68b81732d65bc96c853851f4fe86a0121c48e06d29a9ed6ed8836b600d9b4c18ad1041c501751202713a220434a71792706a9103115529f0719ad38e50c7083d12cd0ca2cb1050ddc0f5b303ade44a5b5136e04bddbd31e6bc098a504b2bc15a1301752cf724901b11cc9945007d4c02809028c3c0cc1317043c002b2420ef1af06f38deed9d3ab4eeed5ad3ad6ac000018a1e3c0e4c980727e0b0a083c27a0889d84e89e0e62b86a8960c624883,
0x15e8ac9083c06c0ef9afbbc6bced9adbab4ee6c5aa3af6aeeb5ab7bb674ecdacbbb6ba00187f1e142419239082825900310d32e42c7f431158cb09ba462c64f4a510926250c7083d12dd4c0290723c82d650080080141351718084c0580303304c5c10f00001c0413f33a00187f1e142c462ea3e4855a49880621683486b9127401ca095921e000a28032863841e896ea60140071e20c4f91f108278918b1a8a6a80452201627633a6003b48e4dee282065a2b1c49318604a52480d6a60cc3895168623c0400400a09a8b8c042602c018198262e08780000e021bb81eb660741b00107271ca2803076009209e368a0a4a18e107a25ba9805358054d489197e108d38a796e0e8d7813346242588283560c0d28a69660d85282595e0adde35e564841d5a77362d51d7b5775ad5bddb3a766d65ddb5d000c3f8f0a16231751f242ad2424989662f24b0bb8f98f41ac00342012dd83895100c434cb90b1fd0c45632c26e9189910f000000a171e0135a49e9062105280310b19e434ab10f000000a171e27a418842462645c4bb88d90c084350090da4c5c1024b7c955ac33569e2b6b02d7aae2492201671a9f52393765a2b1928736361ca181298503f60f0a2492034a18e107a25a588286ee07ad981d6f60d6db8406fe0aadd8374e6484379c6564841d9b5975ed5dd5a7775ad5800752e3cc3c04a3e4846b8508374815a62eb896221c0849310c69dc7027b2e89f5782795dc9d576d8715f604a6d9568ade44a5b5136dfc155bb06e9fd7b2b2420ecdacbad6ac00050b114e4e31ac86d26209c3600991408c358212e805e439712e65a4b89682eea74b79672f29a038a9071c1fdc4020b9427ae203b98e062608116b62b9c60e271417daaa888be1eae4150b8c2749e00770409262908986048a083cb7c9549f82c276139ac9496ae5222b94669e2b6279c18926feb09b1abe37aad052aae2a6a907ca982a1c38536a60cdbf82a69611dbd8356f2251a28296ee07923016b862265f842b760de5b83ab6e102da89b9620a2d981d48a4d920a42140032b48e913e5441b00199a6a01c8ea0760092480d8c887ca18e107a258a280335e3345282595e40c379c62f6bd159210784d85de35e780d81df35f776d75d9b5975ed5dd6b567569dc51b53790d2c00752684c3c04b1162ec698fb226488f9211ad6c03a40d21118083c9920d35282cef00042545c6001a4223010793241a6a5059dea2c09802004006065871bd6864c6098b842602c8780000e02004a0c4868251fa08e3e9e0a109628a00c0075207a258060a105627ca8cae11f334d40a539c6b063b6129519108b2c288c3ceac4742e02506007011c7d3c14212c514018a36a6ead3bbc8696003a903d6864c40609f2a228415ccd350294e74ae11e6b063b4212cd84a54472551910f8a36a6f21a5bab4ee000a203d284258039412544fcb213d3304ecb180028850a2392a0020dc748391d6d845f83d39d3342c3c86960001d1adad3194528eb11429009ab119beed9d2b2420000d69af19a4c5ca2f935c054388f8346111bb1dc99a162570251484bcd490634e414d2904960995880e561c6f0d580f00c0e1a125de3c0141d078ea4605b00c7362d51e434b7569dc00002b2c6b09794401283196a1128487e3294a61e990038e5078690d5220622aa65892f35e04c52aaa28a00db00c7f76ce95921000000acb1acea4604b9d182fa840ccc152464209e31708b2dc585ba054df8b497202e5d411c8b04ee1c29dc31632f828b1e300010020091a05dc7f97125f1f4764922365bcb39794d043c000070101b004b2605ac800db1c1b41c45f3101adc7c0786b2346a80ab79128e383fb8a0bee20101a30a16d47831a315728594c60af7184e5c40ab30021cbc23b2e82089e018284141a920c69c829a52086bc09bb36b2ac90817b5e8eedae86f38c6c5aa3ad6acf09b0bbe6beef1af3b86b8ed9ad8a3,
0x16ac0018780948ec90380a112008e458272e805c360092de59c3582171417dc1024b8c276df06c98604a5d81090e5c4b99692e25a1ab87669e0c9c40208b619e29864b880ec9d007982044a083c27a089aa8868ae51a25984aba0d2ad052a9c4cd908c263c2098917e8485761192682e740bca686f2252da89b6f60d6db8406fe0aadd83770e14ee188968e0fa598366a60ce5f84206c0041c9c728a00ca18e10760081e896ea60178f9532f6bd0379c6564841df35f76cd6dde35e776d75d7b57766d65d6b56000025238701426b4bb13e20e65c8f45c43cc40a713a3024300310f001c7ca9a3f35690c84d4a35800187a472142849f10820c6500310d426424ca1074240008710a836544039410784f41145728d12cc255a0a553899a46298c9439b21184c78413122fd0a0b04242bb08c934173a04180310b4b24251110d29cc448f13f33a8fca534707cd4c198712a2d0c478080080141351718084c0580303304c5c10f00001c0437703d6cc0e8360020e4e39ac02a6a448cbf08469c53cb70746bc098a504a68c484b10506ac184af056694534b306c514019431c20ec0103d12dd4c029b16a8ebdabbab4eeeb5ab2b2421eed9d3b36b2eedae80061fc7850a42275174a60090d61283689791a13e3d06e2ec531c1024710082df06cb880ee5d810982045a78ad6aaa2aab8924880592480d47e529bb81eb66075bd835b6e101bf82ab760dda983306c0041c9c728a00c1d80248278da28292863841e896358054d489197e108d38a796e0e8d7813346242588283560c0d28a69660d85282595e0ac379c6564841db35b778d79d5a77362d51d7b5775ad5bddb3a766d65ddb5d000c3fa90a10e09089d320648918a60090da53035821afc922439714f447c379c6000c3cd53766f4df83832448ce25c1976298a489db762863841e896001d491f94a0e6c913ec281fae3071108295720a813c00f3148413b174d64a4c513ee91cd614140f5a121d613cf5516954b212d346c4b94061c4a8b4311e0200200504d45c6021301600c0cc1317043c00007010ddc0f5b303a0d80083938e6b00a9a91232fc211a714f2dc1d1af026294129a31212c4141ab0612bc159a514d2cc1b14500650c7083b0040f44b75300aac9083c06c06c5aa3af6aeead3bbad6adeed9d3b36b2eedaebb56b400187f1e1424189f2432623a59287364644d8f0826361c98b0aa8503f61312884649e0f0a28366508418127613a249bfa982a1230166c27e922936ad24c52480d68623c1b00107271ca2803076009209e368a0a4a18e107a25ba9805358054d489197e108d38a796e0e8d7813346242588283560c0d28a69660d85282595e0ac8391e416b280400400a09a8b8c042602c018198262e08780000e0209f99d7569dcd8b5475ed5dd6b56564843ddb3a766d65ddb5d000c3f8f0a16231751f24223c01886a962167460b17e6264cea79848940889e0072825900400400a09a8b8c042602c018198262e08780000e021a383e06c0041c9c7358054d489197e108d38a796e0e8d781314a094d18909620a0d583095e0acd28a69660d8a28032863841d80207a25ba9805362d51d7b577569ddd6b56564843ddb3a766d65ddb5d000c3f8f0a120c4f92393a2106041386c0132281186b0425d00bc872e25dd4e96f2ce5ccb49712d0e307138a0bee20105c82a17184edc4077314844c302530408b59292d5ca435510d584d8d5f1bd5741a3250e6c8c89b211850a0cb42642b090af10c00c42cadb82049088415be0d8c7c294bb02156ca334f0651581e453176de44a5b5136dec1adb7080dfc155bb06ee1c29dc3112d4c198360020e4e394500650c7083b0040f44b75300a5e5340712a2d0c479ac02a6a448cbf08469c53cb70746bc098a504a68c484b10506ac181a514d2cc1b4af0560200200504d45c6021301600c0cc1317043c00007010ddc0f5b303a1bce317b,
0x100650c7083d12dd4c02f1f07001ca1c7a0dc9f031a791ec9cc90a7b2aa9dc7aa751e8ac9083b66b6f01b006f38ceb5ab3ab4ee28da9a7f5ede1cc800061ec901d3173541c0522462ee6b4530e8aae24a298644880589d0074826b49e822a9e6162583168e42521934aa6211a584796e2c2dd02a6fc1dc1c0010d80241b93d0d670dad018718389ab01269c0409f8a698c15ee41c598415a5d04128a00d2480d286384a095947e5281e896ea60178f83800e50e410bd92276d3e0634f23d9399214f65553b8f54ea3d1d9b59564840379c6784d85e036077cd7ddb35b4febdbc3990000c901d3173541c12317735a27c530356f4262db8cbb0442a5903e564841d7b570009f4d689f0dad1c848634f23d93a9392ec47cb78fa4f65d93e8c14ee382c39796fe0aadd8b096c11da503989c0b0bca684e64841c00106e4f5ad01898c15dab012984159a70109741041d80207a25ba980a4febdbc3990564841d9b5976cd6ddf35f784d84001ad6486a98b87013e9189f8a600e5055013f0cc4f432c5465f16030354022d4117d5d0684ec274c00872f08ed59482c84614491062780631d443090aeb45052284e390600c6b110109444434a71af026c45329ab4c8294444b114c918f13601d5528a28380020dc6200303304d8310b2c243cea4283060ec0124901a8fca546443f11c951431c20f44b145007d4c02f1f07001ca1bbc6bcee1ae0a36a7eed9d2b2420eb5ab00061e0259234311001c9d86727a1962d1868b0182af8deaba0d19191364230a132158485789f99d21801a2e33621249c839266b0421ab0126a8046110829889d66105698010ca083c63e1484f00c8ae1aaad87514a161a98a66888ae660bf3583a4d5a801420a0d490634e414d2904216584879d485060db00ea8c887eb09b148c78aa51450700041b8c407600a2392a2863841e89628a00d1f94a492037a9805e3e0e003943780d81df35f778d7851b53790d2dd6b56000c3c04b246872c4532309949d8d101513c030d781314aaa9e3362362d5051b53f76ce959210001d49b09a434c6a0501aa3583a4f81782ccac4e61771f31e835b771f02942c07014d3305fb601d51910fb4a1095483e2463c5528a2a3f29492406b1615506ca890b2c243cea4283060e00083718911c951431c25140183b0040f44b75300bc7c1c0072866ad400a1051eed9d3c8696eb5ab00061e02592343962d4da29ad14c3a658265694211a1322688451a90756c03a81c00106e24521909ad24dead052aa41f2a60a8a946b01d8028c887ca18e107a258a2803001d4987b11012c5d8d31f644c91961aa48e244140a01d2eb5ab00061e0258d324354d85a9b45687d49a5cb11d27c0bc166562730bb8f98f41adbb8f814a160380a69982fcd60a7f76ce9e434b001d4987809634c90d53616a6d15a1b4b9622807498a13c030d781314aaa851b53f76ce959210001d498d3611406b0538634ea4e53c9784ee3813e9b34f69a4b7967b1e26ac38afb02535c38536fe0a9bb81e6f2251c60e271417c36009b862c6dd8b0b66636da8f0b90716e309c0d68d84f00c14a162660bf97c0ce5b04795c23cbca684e64853faf6564840379c6776d75d9b597569ddd6b56780d81df35f146d4de434b000c3d923616a6d15a1b4b962280381ad14c3a4d60c76c27e9a18c447e52a2392a2863841e89628a00c0075261ec4404b17634c7d91324ad09081b8913f55a49bb601d2cb456323226c784131b0e4c40984302530989442324f0785110832841ccb93f05913ce097753ae30715c82a1314843592920d800b4b08e0e4e3b4311e6b00a9af0266a4489a714e694531a3120ddc0f1ab06029412cbf0852dc1d4b306d2c4145b303b2bc15a3f35690c84d4a3580ec0114500650c7083d12dd4c02d613635483e31615506ca890b2c30a0c190f001c7ca9ab2420f01b01b16a9eed9d3ab4eeeedaebb36b2ebdabbad,
0x1044df4835b92f72d0343480e80e14435402330021a411980f44b03b005d4c0544c1a4001231ad4844f43817613ee183695d00c41c9210909b064404170a80018931421c430850053787248481f84c50a1201c000c859190e21800ca106527801e2c06027e2deae9af28a00ca18e107a258007526aa0e4a013a4866bc29dc3162e1813cbe06722811b525145d00ba4402c5c45016f1f49045b13e2085e53424901a8fca51431c20f44b3540233002193b372d680c4c60aed58094c20acd38084ba083d4c050000e06b45209f48c5d93e06d2e49088223e48805aa632548233224a986884109e00728a00d2480d2863841c00106e4f41d8022825651f94a07a2589d9b96b4062630576ac04a6105669c0425d041ea60280007035a2904fa462ec9f0369724844f8820164827a1219b048a24ab10c6abc61aab0e88be34e2d8678a61912480d47e5281c00106e4f41d80207a2580075269ed5dada462766e409ab2421eed9d0001486bc099ccf76ce8001ad148ac4db1cbf76ce8002af35a640aaf87320000381774f65547b787320000bba791ec3d7c39900009dcbb8f51e9e1cc80004ea5dc7a380f0e640000704f25d4d8a83f0e640002772ea6b141787320000382772e66ad40f873200013a973352161e434b00133452858166f21a5800ba027c5989e784d84000a198d7284f0b2784d84005ca13e2c82bbc26c20026309f0aed41e0360001314529a82a0f01b00001437226215038af01b0000b9027cd209d77cd7c000a19857184e89c77cd7c005c613e2702b3be6be0026109f0ac53dde35e0013045294f076ef1af000143302e203b0aaef1af000b8827c2a843778d78004c013e10c44bbb6ba00050dc3112109ddb5d0002865f842162eedae80013f2fee18b11e6ee1ae00097a29479a74770d70000a1b812f0cea04770d70005c013e6608ebb86b80025e09f23a3c9db35b0012ec528f20d8ed9ad8001432eadf06c07eed9ad800b7c27c1f84176cd6c004ba13e104c7bb56b400050dbd31e80ddab5a0002865c99769aed5ad00013f2e6de9941e2ecdac80096c29478837766d64000a1b760dc1d3b36b200050cb70742c1d9b5900027e5bdbb1609cdd8b58000286dc98e4e4ec5ac0001432d4c698e762d600009f96b6e4bd84075ed5c000a1b6e1001b3af6ae00050cb306c32dd7b5700027e59db719626dd6b56000286da89b050eb5ab0001432c4140f075ad580009f9636d4780257569dc004ae14a0940ebab4ee00050db303a0add5a770002865782b31aead3b80013f2bed997a4acac908000ba0e54a28e456484000394ba23903fab2420001c75cb0fec1159210001721c69431c4ac9080007197247105f5648400038ab8e17c102b2420001c45c504014d59210001709c3853372ac9080007097049b82456484000382b7e090bdab2420002de38123e0a9592100016e9bf82a4a8ac9080006fd6ec8a17a564840005b86fa4181aab2420002db37b06a251592100016d1bc89403cac908000b64ddc0f25356484000376b6641431a7f5ec0013a2764f49c93e2780c6054d8b54000690d51ac35c698d41a202a05cbdaf40005d8b91782dc5c0ba01701828da98001482804f00c0121bce30000e01a83600902e5c4b4175046dec1ac8b04f6dc65b870a72c81f5c3162d1818cbe0665bcabc4a044d494513c00e4ec2724402d12441a413c65e534145006924069431c2d5008cc0086e20105c40aa0e00083727ad38084ba082d58094c20acd680c4c60ae0ec011412b28fca503d12dd4c0517b5e8ac9083af6aeeedaebc26c2ef9afbb66b6ef1af0000e06b45209f48c5d93e06d2e44f9213442083a4d490634e414d290496088050a3b6c031c007523546b8d60e9048e0c4cdbe0d962c2f4bb020d3c194530c84e8a62433cf1719a560292d60844c42a01a804dc91c41b44bb8d4fa0d800b7703c0e4e3cb10516cc0e8a001827c53145,
0x1001d489e13e8a630c19b524992fc58d8e4db70829b8618722851b1e1f0c98d2b22204c8027b1a11b248c648e1df23025486042e383fb8a0bee2010382049728595c61397102adbe07fc7c0727c0c69e47b27b2aa9dc7aa751e81c435a7314a000bbb0e00a1acd689f1643750713ba547d88300684e72484999216bf50887b21a57293881846968048148262e087800001c7987005636c8591b2763c3e00393f16c4f475a4002c90cd793b3725041e2470a49149ac570d556c3ab530fb63c7731e1aa51401a4901a8fca51431c2d38084ba082d5008cc0086d58094c20acd680c4c60ae0e000837324e08125be07ee383fdca164e282fdc61389f031a791ec9ecaaa771ea9d47a03b0040f44b75300bc7c070710d69cc528002ee1acd689f70d22c618090da7ec358490e21ac0047aafcddc5f1210e21ac0027314a9a03886b0005e44780c14a5045081d3543e2d901e6ec1ae3d85a61e2f84f8b3ba2391caa02930295960c3a68b26098b842602c8780000e020048f9e3e038bb08f0001c43580400a098018190123e4038088262e087800a2e3010980be3e038bb08f0001c5878be056280f84ae11e6b074f534f26bc09ab127c5e08e0a53b96cc82b771f06ac07a7b323c788b34217c0003897611e59a3d06b2f27c1bb8f85626d8d59a714a162660bf35829c50828960995968ac6361c9882598603fa0f15a214018869962123f4839608521cd92088010011b00ea00a09801819070005871fc06e3122392a8c887ca18e107a258a280307600a8b8c08262e3a980542602c8780000e021a10be0001c4bb71e22c05cba96c2de688b99a12e26824698b91280243916710081c2137704092e2055b80662df03f2f27c0d60be13c030529415627b45081d3543e2d901e6ec1ae3d92c0001c4bb34217c598bc92c0005d9a147b2580640100461c510028c300002003412a6acb0619bc0080118aa26006508048d09027f98992e6444099004f6388a58d08d6fa41a3fb3c91c3be4604a9109aa430216f60d6dc97b0d4026db8cbb086d25a0680da426c110a9640f9a407468c0c41c28871417dc40206a8045c2137704092e309cb8815660043b80662df03f13c0305094c4f818c858cf21a5588780000e0213d9554f23d93b8f54ea3d38f80e2ec5753992189408a260d2aae248528ebad04d9220164823301e89647e5292480d8c887ca1a7f28a00c1d802ea60280024635a4e92113d0e03ac689082df0a8240022dac98d2b1a11ac5c5eb1f1472488dc8619320c3bc8b04e1b00486b096e081238e0fee20105be0d97284f5c407762c2f4bb02165c3f4c703164417cc1022d3c56b5b15cd5544036002e1c29b7f054c3ca603938f70c44dbb06e0ec0114500717152c5f0f49046603d12dd4c0571f01c9f031a7b2aa9cc90a791ec9dc7aa751e8000d69422749089ed560e05dc860a129805cb799f2ea08e4088791609c360090d6086439712e65a4b8968704091c4020b7c1b2e203b9760426081169e2b5aaa8806c005c38536fe0a9be9066f60d41c9c7b86226dd837b7263adb8401400304f95daae248528ebad04d9220164823301e89647e5292480d8c887ca1a7f28a00c1d802ea6028bca68000918d693a4844f4381762ba05cba8462de230b9aad90c086481c30d40243695d2e25a1bd83570e14edb8cbb862c65903e97c0cda30316a4a281c288718389c40206a8045c1024b90692e205598010edf03f076008a1a7f894089220164823301e89647e5292480dea6028bca68000918d693a4844f43817613e5740310925041caec2722709461008008014de00328442c6790d2ac43c00007010c54f4b132ebc7cc8b2249ec8085a7a0c76488cd900989e4bc2773569d4d4c8f2032345258531360c4c58f1345c88227d21229475d6826c9100b23f29492406c6443e50d3f9450069cc90b880417102ab8a0bf7184e37b06b6dc65cb207cd1818c4a,
0x100451401a4901a8fca51431c20f44b75300bc7c0731f14722c2d0710d69cc528002ee1b4d689f12214dc309ab862c6c707d97c0cc0027d0da6b44fb531140a9bf0afb762c2c30c196c11c0027d0da6b44fb4b1100041c8ea06e311b08bf68440e6685895c0941d8028c887e2392a2863841e89628a00c0075235a2942c3036b2afd5808a358054d790735216cd387034a1bcd1844b9050cd594198a6a26094f95c095c6344148459c41170d802435891920aba4610064860d902b58525848508800a09987014010168038088262e087800a2e3010980be3e0383886b0005de4585a27ed2916ab01152d8788a417c6b04889f1676ec8a5d11c8dfcffb95402c6c3941e2b520ced3174af06850c9934ccb4564301fc428440080b4000bbc8b0d62443313e1864f54445810b148192413c60d800b45052d507c83938ed392acb10502800627c0c69e47b27b2aa9dc7aa751e80ec0114500650c7083d12dd4c02f1f01d6fc1238304321c469af19a6b0488710d69cc528002eec683589e1482f91d9ab2446bc098a014e2955536018fd4c02f1f01c000bbb1a0d66b0488e935a298d781314a771bb94b0d402436905afe6c923891686220d59bb65a2b19287364644d8d872630961881308604a6140fd84c4a20f0a283a8508400620e2f98b0aa8365453e0634f23d93d9554ee3d53a8f407600ba980561c052098b821e0038f80e21a572119f40101698f0d50e21ad398a50005de4590a110054d790735a40cd485b34e1c0d286f3461126094f95c0945211671045e461006407d61281f3566ed9191384c4a18c25883a851a188864a1ce140fd61c0500405a8262e087800e3e03800177916424369051d26b4819ab2832b8128a422c1b00486b17cd0c443250e66bd3e4282c1d4c02b0e0280202d41317043c0071f01c1c4358002ef22d8b90717c298d60e93560c12389095e0ac5000c13e2cc529dcba2391bb94b72a8041d802ea6014d7a7c932699968ac86058abf9b268622192873850581870148262e087800e3e0393e0634f23d93d9554ee3d53a8f40e21ad398a50005dc04b1720e1ac5f0b54200688600641e8e506a384168dc8595b21249c83926a4cc5a113150041688780042602f8f80e63c354001779160202d00c13e15c5084298e0b65f05164eac0d50e9926414d68b20d40243691635e04c529dc6ee2fabf9dd8f6169a19fc61e098020044ea3d13b8f54f23d8038088262e087800a2e3010980b07a25ba9805e3e0398f0d50e21ad398a50005de45808004168d793b3729080b14107891c2924526a904d6c570d556c3ad4f30a0e00083727ad4c19b5a030d5809354022d38083472126b00a9ab0a269c2e9a50b86a4349a30a12fc58cc60af3082b4c00872e82089e01828444dc20a6e1813a7c0c69e47b27b2aa9dc7aa751e80ec0124901a0f44b23f295d4c02f1f01cc786a9af0261c435a7314a000bbc8b1481b48b00727a3309f8b6480059219af2766e4a083c48e149229358ae1aaad8756a61f41c0016ac24daa02f69c17ac78ee06e64ac9118b2012ec509970e14dc505f710081c1024b862c6e309cb88156df03f13c0305084297c145c73466b41f8d50e9b2c4bcd68b24f818d3d955076008a28034920351f94a2863858f0d535e04c529dc6ee2fabf9dd6867f01e896ea60153b8f54ea3d13c8f68f6169878268262e087800a2e3010980be3e039398a50e21ac0017791600802c930d64143313e1871604293d510d507cc52064d387c2413c60d800b450520e4e3cb10502800609f1649f031a7b2aa0ec0114500650c708a53b8ddc5f57f3bad0cfe03d12dd4c02a771ea9d47a2791ed1ec2d30f04d04c5c10f00145c60213017c7c0727314a1c4358002ee014359ad164081c484bb880eec882f9820440027d0d66b450b541f2091c1899b7c1b2c585e9760400027d0d66b450b4e1f001ca08bb276190a28032863841e896,
0x115c5099102e64006e6105698010c0010e35600c8609f12e5e84f00cb640785082b6ec25e570308f41b8d50e935e04c52aaa6c031cd6891ea60178f80e0005dc36b0f0dc0041b8ac07264c500a70760081e896ea60178f80e35a244001770da4f8018ac2844345cb2205cc800dc1e1573082b4c0086c685389e01843c001aa1d26bc098a5554d8063f5300a0038f1ac00628053820b880edc484c98206e4684f6422cecb87eb220bdad8ae6aaa21208cc8be1e89e0072822b09d93807264e588284f818d3c8f64f65553b8f54ea3d01d80228a00ca18e107a258d50e935e04c52aaa6c031cd6891ea60178f80e0e21ad398a50005dc3693e0060dc508ac13d72c3fcc705ae3ce5327090e282fc2b0db7184e90600c1ac25cc305c42c3c90903ee208bb232850900e48c20043c001aa1d2de44a5b5136dec1adb7080dfc155bb06ee1c29dc3112434a73115532c4141af0262955536018fd4c029ad123c7c0717911e1c4358002ee1b4018a1b21659908b319321c46b8219082caa31b2de4180310b0f24240fc24038c800dcc015962c2f34f064918acc531769f031a791ec9ecaaa771ea9d47a03d12c8fca51aa1d20240a30f03304c5c10f000434a73115532c4141af0262955536018fd4c029ad123c7c070710d69cc528002ee1b4018371425045602f6aa21ac804caba0d24684f71008190abbb880ed3e0634f23d93d9554ee3d53a8f43543a4d781314aaa9b00c735a247a9805e3e0383886b4e6294001770da0dc50a479802b0103890997101dd9105f30408b5510d5741a48d09ec840e42503e420b7b1a11b21864b820496f83658b0bd2ec082462b2d3c1914016714c6193f17e4f456002008014ac10d29c0240a31717ac4c973111fec3c374830ef1fc76c7d1d91ec4b836002dfc1537b06ade44a37703c0e4e3dbb06f6dc205b51376cc0e8a001827c488a50b001c0427c0c69e47b27b2aa9dc7aa751e904c5c10f0000ec011450068fca51431c20f44b75300bc7c070710d69cc528002ee1b4d6891284c888132009f2388cc8c098e282fb880417184edc407764c49cc302564417cc1022d5c3b35510b16c95c590cc9f031a791ec9ecaaa771ea9d47a0360020e4e394500650c7083b0040f44b002008014ac10d29cc4c9747f1dadec1adb7080c447fc7d1d8de44a5b5136c5c5ec830eedfc155bb06e0240a30f0dd1ec4bb7703d6cc0e8a001827c488a50b1d4c02c1317043c00007011c7c070710d69cc528002ee1b4d693f17e7c59110264c72a47119634235c707f71417e430c9b9427ae309d704092cb87e98e062c989398604adf06c6b62b9ab8760d63e2c585e9760422f8d38b619da783227401e298c34f818d3c8f64f65553b8f54ea3d1c3853b862241b00107271ca28032863841d80207a2580100400a5608694e6264ba3f8ed6f60d6db8406223fe3e8ec6f2252da89b62e2f6418776fe0aadd8370120518786e8f625dbb81eb660745000c13e24452858ea6016098b821e00003808e3e0389e8ac2f223c3886b4e6294001770da6b4a013e1660188386d2161e48481f8541221201c64c6959004f92446e4604c71c1fdc4020b9427ae203bb2e1fa63818b220be608116b62b9aaa888be1e93e0634f23d93d9554ee3d53a8f406c0041c9c728a00c1d80248278da28299620a0a18e107a2580100400a5608694e6264ba3f8ed6f60d6db8406223fe3e8ec6f2252da89b62e2f6418776fe0aadd8370120518786e8f625dbb81eb660745000c13e24452858ea6016098b821e00003808e3e0383886b4e6294001770da6b49e8ac2da00cf8b261bec886f56218d578c345f1a716c3393a00e5041e4570d4c5c3e353114c6854a4602c914495561d114c61a432684fc1655310913c1cb4b110904d693d04553cc2c4b0620e00083727ad680c356024d38083472133182bcc20ad2e82090f0009f031a791ec9ecaaa771ea9d47a03b,
0x106e0d80083b00450c7083d12cabcc81ac1d3d4c02f1f07001c7397701c1c43580035c1ac50b1a0706a9203200dc265c1024b165dedf2554f4189a783248e0d229858ab82181b001076008a18e107a259579903583a7a9805e3e0e0038e72ee038001ae0d62858d038354901903550dc01c9d8ce2825652383427e1989ea88ab821a2c0856a80466003bb8a081c485a48278cd60e93561b99198268ac92958dda9a6e90701a64207188b0741a1861281f82a48ca18e12105bc1b00147e5281e896492034a28030760098781907264fa98058262e38f9524268d5088dc41677c0487221e494868b9a4444a0f0ab35e04c000031481ac50b1b0b41b2df824976169c18212e65a4b896890e5c5bd835b6e101bf82ab760dd579903583a4d7813ea60143886b2ee038000a40d62878f038640d11911aa712168ce3530fad5017b561269f031a7b2169dcdc27549b6488c590096e282fb880417184edc40769e4bc4c305d3040dd8f2800d8008393260ec011431c20f44b75300ac840e42503ec8cc152b1ba8380d20d0c2420b7b0f03304c5c10d173c7ca910f24a0243941e15682cefa111b884d1ad222249cc5297911e0000186b142c6cd586e0bf7184eb8b2cf30c0916e02ed5ca417536357c6f2780c69183127b2169dcdc27549b64025b880417101da7d1f330408b550b11481934e020904f19ac1d26bc09b791296d44d8360020ec011431c20f44b75300a1c43597911e5dc0727314a0005206b143c781c320688c89574bb2e05c8d505a1864fc3313d511160428360020ec0103d12c003a903848114daa8582cc5e44797701c0023d84f024d5cce036002d4c19cc213ad507c8393272fc210a001971c2f89f0aae2c77dc504123c81389094c8cc148d09f4ac6eb210388380d20d0c30940fa111b882cef9082df4888931a11a4342d1ac1d26bc098a53b8ddc903433f8c3c0c8020080242c0051586ac4886a0121b4371431c20f44b03b00504c5c27c0c7d4c02a1301643c000070109ecaaa791ec9dc7aa751e9c7c0727314a1c4358002ee038125be07ee0c1089e17d21c4686a0121b4370a53b8ddc902751e86ac48a771ea9e47b3433f8c3c0c8020080242c00515801c0441317043c0003d12dd4c02f1f01c9cc528710d6000bbb1a11a2d50827be3e038048580005dc8685a0182844809f0aa918535c50402942c3890946b074c8d09e6bd05b250e6c84613161548413dc2832d090af41b2a24305390b2b70884130e02904c5c10f0000ec0175300bc7c0731f14722c2d06a0121b4371ab1221c4358002ee0242c01314a770d70e96ee481a19fc35a2c9878264ea3d13b8f54f23da098b821e0028b8c042602c1e896ea60178f80e0d40243686e356245398a50e21ac0017700a2b00310b2b64249390724c0008710c84629c0310d2bc42cad90924e41c934251850884100800800c53b20122014c000701043c0071f01cc7c51c8b0b4000bb9ab1222d50827b21825c4f00c14229c0481461e066098b821e0038f80e14a5040017735600c5394e2185bd8896e63448a588280d40243686e61e066098b821e0038f80e21207e1201c6402443886b0005dcd580314229c1d8a00197141009f086e24254c10372342786a0121b4370a52821c4358002ee6ad900910417101db890993040dc8d09ec84a132215d6441790d29cd5442836002c4554c590cc0e4c9cb10504f8560a014e00802009028c3c370053006a8749af0262955536018e6b4488070109f031a791ec9ecaaa771ea9d47a41317043c0003b0040f44b75300bc7c0731f14722c2d0710d69cc528002ee1b43705fb8c275c59199860ba47902b2624dab8768b64ac9f0ac06c0041c99314029c010040120518786e8262e08780000a600d50e935e04c52aaa6c031cd689163e28e4585a00e0201d80207a25ba9805e3e0393e0634f23d93d9554ee3d53a8f40e21ad398a50005dc36b22,
0x135bd48a0872114d483527c41f1581e14000e4f432c580c15741a2460c44ec5d13f0589ec85c5118b13c1cb210380e000c2503e50c7083727a420b783d12c5140183b004d346c34b08ed680c356024d3808354022abcc830f033d4c029ac02b04c5c71f2a46ac4b90f24a4345cc1e156c68374b93292dc585bc23f6e815590098e008ab7e2d3234524842d66bc0986c0121ac174c20ad3182b9a30a06a434cba0826942e1a70bb30021b880417102a97911e5dc070710d6000018a413e5cc370b52180190801a416b1c8386d2161e48481f41e8e906ac6a5cc7a150488480729431864c37d90034ac431aae06048c3ae2f87a8b21949e0712762e92193427e0b0048148a2316a988489e0e587819070006098b806e4f41e8960760090980b21e001a68d869611dad0186ac049aa011ea602b8f83869c710d618a00e39e6004398415a630570e21ac0000335c27e5b4b86341b84434a0729f05044e0584f83893b1164f41144d0e912c188380020dc9eb5a030d58093490d0d1c1f34e3886b0c531b0dc0f44b7530f00ed2f3450b52d4bdcb31976e0835b606adf043b7a2d12005e1af0261b00486b05d3082b4c60aee20105c40aa5e4478710d6000018a413e5c42d0a948c566ab0e828001e298c328a00d1f94a2863841e896001d498d34f0724f09d13e0e2229a906a4f83ee2b03c28001c9f8668b0182ae83448c1889d88b27a0893d90b89a1d2258316420701c00184a07c1b93d2105bdad0186ac049a70106a8045a486868e0f95799061e064d60158262e38f95235625c8792521a2e60f0ab35e04e6105698c15cd18503521a65d04134a170d385d98010ec804c91a23a598cbb6c0d5bd168710082e205596a5eedc1066f821e400bc0d80243582e28a00ca18e107a25ba9878076979a285a2f223cbb80e0e21ac0000314827cb8b1b0dc01ca08fb27e2809d88b27a0893e9b389a1d225831b025341c0016f2250a18e106e4f6da8f007a258a2803076009ad0186ac049a70106921a1a383e9600a7a98053580578f95235625c8792521a2e60f0ab634168d781398415a63057346140d4869974104d285c34e1766004396632edb0356f45a1c4020b881565a97bb70419be0879002f0360090d60b8bc88f0e21ac0000314827cb8b450b401ca08fb27e2809d88b27a0893e9b389a1d225831b025341c0016f2250a18e106e4f6da8f007a258a2803076009ad0186ac049a486868e0fa58029ea6029a71c435862a6105698c15e598cbb6c0d5bd168710082e205596a5eedc1066f821e400bc2f223c3886b0006b83689f2e2d158d05a02e5cc5217111c5d42316f11923025486042e20103820497102adbe07e278060a105c5dc0717911e000018a40d60b814b440dc6b0749ab05dd4c02f1f07001c73b1b0b52c4141af026000018a40d62841702e98427591942b8e17d9001b7163be6003b91e406e28202e45c1c49712de23243021704092df06c21a53a5d8716225ba588286f60d6db8406fe0aadd83721e0038f83800e39c3886b2f223cbb80e00000c358a16346ac170768b619dab01227401e6109d2823ec9f8a0b8e17c9ea882e005dc59186a8044b99abb2693a6003b4ec18ee28204ea4e53d9774f27adc49712ea118b788cb1426643021704092df2554fa3e1a787221207e1201c6401b9209e33583a4d78136f60d6db8406fe0aadd83728a00c1b00107264c1d8022863841e896ea60178f83800e39d8d85a2f223cbb80e0e21ad398a500000c5206b142d10d506e4a2c9c245962350ac36b8e0fe418995ca13c4f061cc70304fc5bb5b2f89080b27a0c491c54a451245045d93b0c955856c5206492406a3f2940d8008393260ec011431c20f44b75300bc7c1c0071ceabcc817701c0000186b142c68d51ad480421a787215b55c54b4e4aa918315bf0489ec85b8304364025c872e2e20105c407730408b550dcdec1adb7080dfc155bb,
0x107a2591f94a001d498fb52282110453520d49f107c560785000393d05c4ec5d13f05914462c4f0720e0009431c20dc9e83d12c5140183b004d346c34b08ed680c356024d38087530152e820cc20ad3182bcb71612e4ca09e0182841bdba054df83bc821a96f08fb8022b210b597911e2940e0002e61b4d682e16370829cbe066e184d3520eb638bc55a0a49e031b1e2da9ecbab1a622c482a41e1450582690800c42ce910732b074bf90d11a0100200904b60c4c37b06b6dc65b261be9f484cb207d5886334606317c3d44a0449d4d4a77356c5c3e3193cd5559580701043c0071f2a69180f93b17514462b4d1b12e4ca5bc23ee008ac842d690c9a5531084fc1644f0720e00083727ad680c4c60aed38084ba082d58094c20ac0ec0103d12dd4c0534b08f2dc5809e0182841bdba054df83bc821a89cc528030322940e0710d6000b986d35a4f41721621454615b208342a80031621cc9c0482500e4f4759412b251401a3f29450c7083d12dd4c050710d6000d693e4844e92301f0322940e000006064098a5038000d7813320ab8d19ac02b740a29af1b2e50653824e32615997202e5c41716f03e5d40e06c012ab487aab21caa486aa72181ac24db203c6a42d9a70e0694379a3088dd8ee1ab2832ec794ae04a1c43597911e5dc0747b09e0005281c320ab8d19ac02b740a29af1b2e50653824d9261594bb1e46aca09a3088694379a70e06a42dcae04aa9c862a921aaac872ad21f6c80f06c0121ac24b763b81c435c7b09e0005297105c641571a3358056e814535e5c9ca0ca70891e4c2b197a3ccd5941346110d286f34e1c0d485b95c0955390c5524355590e55a43ed901e0d8024358496ec7703886b8f613c000a52de07cc82ae3466b00add028a6bc83b94194e2143c98569304a79ab28268c221a50de69c381a90b72b812aa7218aa486aab21cab487db203c1b00486b092dd8ee0710d71ec2780014a5d40e0172ea08cb98d42e2678b792d91609e418778fe3b63e8ec70e14dbf82a6f60d5bc894b86226dd837b6e102da89b1400304f8190d80243582e0e21acbb80e2f223c00003148064822470689f44455c0c0d281ca4316f1643344e0584f80e3210320e00083727a5043903d12c0ec0135a030d5809354023d4c0534e3886b0c531b0f05cc371710b53182bcc20ad300219af0261b00486b05c5dc070710d6000018a413e0643293c187160304521d15741a557152918388380020dc9e83b0040f44b7530140018d1ad69ed55abb5b280c809f01c0f44f061c5e18d148745631bf55c54a460e24fc48b270910ac3690600c42c3c90903ec8ca1424038d5008cc0086504391730dc5c42d06c0121ac170380020dc9eb5a0313182bb4e388d58094c20ac0ec0103d12dd4c051ac3146bc0990d11a0240a30f03304c5c10f001c7c1c0071cec6c3c0710d6000018a413ec840c8eb4866bc9e0712766e41c00106e4f41d80207a25ba980a0e21ac0031a35ad3daab576b65009f2460e2411238de4fa222af1866940e5218b78b64ae2702c6ac04a6105607a25ba980a2ee0383886b0002903689f2e46b41cb2227e2445aa104f60038f00821a234822470689f44455c0c0d281cc590cd1381613e00e4f446a4335e4ec3c1410e4c9c243210380e000c2b1a30940f9431c20dc9e9082de0f44b1450060ec0135a030d580934e020d5008b0f033d4c029ac02b04c5c71f2a46ac4b90f24a4345cc1e1566bc0986c0121ac174c20ad3182b9a30a06a434cba0826942e1a70bb300219710b45cc3717701c1c4358000062904fb1b0f00d2ae06048c3ae2c8650e21ac001ad6aa0e59013a4844f4468dfac4319230ce8be34ca18e107a25ba9805001c79ad909072c989d87804722c1397402ee1c2996f41d70c58a7d1152f819b520d51581e0380020dc9eb5a0313182bb4e0212e820b560253082b03b0040f44b17911e5dc070000da27cb8172,
0x10d6000d68a1e3cc4002b1306ca50350094f418c368274f26c53b9ac91408cba0174ea4e4b7a0e2e23ed231592800d89f85b07a2591f94aea6029c3853b862259099901205187826a2e3010980b8262e10886521e000bc88f0e21ad398a52e60b8bb80e0006b450f1e62e0158990941e9f01b04b0d4025c4020b2242c36827b880ed3d06291408e6081148e1f0ba0176aa162a99c12de3e8b88a08a45962702c55e641a584796e0e9c3853b862241b00107271ca2803076009209e368a0a6588282863841e896ea6028d582b0e21acbb80e2e60b8bc88f14a070001ad143c798bb204f84fc2db8f27801d2101f2763392385b68e0fa598366921a25a98d06c0041c9c7286384a28030760081e896ea60298a0808303f0001ad143c7802b1321283ca013e06c544859d1834c360b309a3e8d28da330004398b80562684432b9027801d2101f2763392385b27e13d3e8492821118f081a4c1ed0801a628201068618303f0840064166a883859216285078dba327c98915882a2560d8e6a3e444020040120c1a383e9660d9a486896a635a983397e109c3853b862241b00107271ca18e128a00c1d80207a25ba980a00e0208780042602c8694e006064001ad143c798831606001c9d88b27a08a269c0896612a81e5a9c4cca28032863841e896001d49a334806ec4d8a94027c91c2d8eeb1c6dc350094f418c368274f26c53b9ac91408cba0174ea4e4b78fa2e22803886b4e6294b982e2f223cbb80e001d49c331f4f84fc278172ea08cb796a2e25a24582790a455c40200d8026e203b0d63e6608116aa1622916527c01c9d88b27a08a269c0896612a81e5a9c4cd230624f65d6c1ae055e641a383e9660d9bd835b6e101a486896a635c091fb7a63dc3853b862241b00107271ca2803076009209e368a0a6588282863841e896ea6028d582b2e60b8bc88f2ee0383886b14a070001ad143c7989b152809f4249512169660d0aa61c052098b821e00001819001c79883160120c00a00800904c5c0052b0434a710f00001c0431307ac44b730f060c5c22f1f01f2bc15cb10512cc1b4b707400c0c8001426ac158f84f883da783228001e2985827619c9f86627a195209e38b41da2c08568a0a5ab0126a8044d605a06c004a18e10721241e89628a00c1d802ea613e588289842766003b140032e385fb8a0804faa17163bdc484a6f6621bc9870d40243682e91e406468a48fe7663e9d82f223c5281c2ee0383886b0005cc17082010012118a700a5608780021a538038e563e1458983d62e1178f80f622aa4d523b9620a25983696e0ea5f842006064d7813000284d605a4766ac079ad015c78029af02600050f5309e71ca1b9535838ca28031400304faa16f66223f9d96f261c350090da0ba3e9d84fa124bc88f14a0703886b2ee03800173073d48249103548ecd69c72762e8a18e18a23141e89628a00da69b5ea69eac49c270247ede98f1400304faa16f66223f9d96f261e3e9d80d40243682e9085acd78130e21ac5281c2ee038001730729f42485248c05aad87548aa281c058276139218b74822da29165892a649f049282111a49b468e42ac2989b06261be9066f60d5a987d96235adc97bb6e32ec789a6225f65a0d79640f5c3853a325cd8a080624152e18b16a80bca18e14206660c0fc82c1360a92397c144020044f838d1f94a07a2592480d2104f18f16d012343a980521e0000380864c0b59001b6383698b845e3e03d8d18a354054d682eb20131c402034e174d285c3521a4d185096e2c263057b88156600439784765d04113c03050837b740a9bf077904352468a4006064d781314a070001730da0b80393b1164f41144d0e912c188380020dc2403b004514019431c20f44b000359d49aacb068cd20a013e09201c9e8652764e22c08528a00ca18e107a258001acea4d565814027c0dc2414606c006ad0520721a9231598ac0f01d802,
0x1216bf50887ba4e2058f9b7b1e3b8a0a9491408cba0172e2124b792d8fa7f6c01744f418d3b84227613a249bfa982a0a28032863841e89621a23587826008010038088262e087800a2e3010980b2f223cb982e2ee039398a500606400752688de1a434c700e181ba7ce3cc440406b4f09d1238425828380d5182fa83430a0b16905491a130160100200701000c0c800e3cc4404210212164039411f64f5ca13f140514019431c20f44b17911e003a927c0d691c9d27b2e2124039411f64fc5013d7265c00b96f2d5214e11753596217314500650c7083d12c5e44797305c5dc07000ea4e013e06b48e4e93b84233f204ff16e273611708710d65e4478006f81ad3a83a1864fc7d13d2ae5b80b9712d0e20105c407730408b550b11481934e0212e8365bf048e0c4c97536362cf5b7b06b6dc200360020e4e39450060ec012413c6d1414cb105050c7083d12dd4c0527d03c5e44797305c5dc070710d62940e00035a28435a7906c18d3c9784ee3813aade4f65d2c789ab0e2bec1898b02535398a5000de1bd37e70c9f18886d0605c6430c9710d09c10240d8026df06cb16178358f8976041a7832b20bae298586a8079bd835b6e101bf82ab760dc1b00107271ca2803076009209e368a0a6588282863841e896ea6028bb80e0e21ac5281c0006b450a7d03c05cba8232de5a8b896891609e4291571008036009b880ec358f9982045bd835b6e101c091fb7a63dc3853b86224b982e2f223cbb80e0e21ac001ad1429f5aa01e092c51863122fc9f027c1952f05ce8b1e1044280342314e4f8c09412c84ec2710d32c4247ec4937f0a439d4c150c904824603c41c2cc1537cc380a3450532c4143870a770c448360020e4e39431c25140183b0040f44b75301504c5c10f000c400e8710d6000d68a1e3c0240a21e8ba4789d01f4864c49f81e4fa926c01744f41895799047e528a18e107a25ba980a68a0a65882870e14ee18893560ad870148262e08780020e1660a9be620074bb80e0006b450f1e0129180f0a784420886a9363e13ca18e107a25887800001d49c371e0129193e13f03c986acad36a08bd22016978675219e7b824deb014970ad05ac1080d4026621500da262e48e2b045d6c6a4a71a9f53d06248e241928736245f98ea218505820b9d020c01885a592124c1870140100100283021a539579904920351f94a6ee07ad981d6f60d6db84006c0041c9c728a00c1d80248278da28299620a0a18e107a25ba980a3560ac038088262e0878000e21acbb80e0060645281c0006b450f1e62007427a7d5ca4f8b1d862ec4f49927a0c491c2132263ac7840d2a4794983db182fe8417ec1c3a44280310909b05c2a31306c41c2cc1512ac3c132af3208fca51431c20f44b753014d2c23cb7074e1c29dc31126ac15c1317043c0051718084c0590d29cc581817701c000d68a1e3cc40028301dd638db86a0129e83186d04e9e4d8c8a0469dc9d17402e9d49c96f2ae9f42d9712d0e20105c407730408b56662d554445a43a4f00393b1744fc164513ef13ce0d543cd5483e55e5acdec1adb7080d2c23cb7074d346c4b932ee1c29dc31120d80083938e5140183b004904f1b450532c4141431c20f44b141088d4c19cbf085d4c050710d69cc5297911e5cc1717701c2940e00035a2858bb1963ec8d2384202e5d41196f2cf22c13b8a4dc1b004d924a01ac7cb791296d44db870a770c449712d0e20105c407730408b7b06b6dc2017305c5e44797701c1c43580035a285aa3574fa16cb8b8804121864dc4076e08124c10221b004dbe0d8d544358b0bc1ac7c4bb0215741a34f064918acc5317650024a7c06c8380d314100c84cca0d0c30607e10800c42d7ea110ca8fca537b06b6dc2037f0556ec1b8360020e4e39431c25140183b0040f44b753014434a73160600240a30f04d45c6021301704c5c10f00041c2cc1512a82cd55193e45dc07071,
0x10d62940e00035a5009f17103e21e400bc0d8024b80170d6264ba9b1b167ad3c0634ea4e4b79676fa419bc8944f65dadc97bb6a3c18b23f9681a258029aa497da407468820e279d689822e2404e27401c9e81d28a00ca18e1704092df03f71417ee309c0700041b93d6b40626305769c0425d0416ac04a6105613c030508140760081e896ea6029230162820793b8e027e0443886b2e60b8bc88f2ee039398a514a070001ad4f9619a581d04321c2306a0125d00b86d0e45bd071711f7d4c053820496f81f89e0182840a0710d65cc1717911e5dc070a5038000d6a7c2820780b9753625c4b42780c6dec1aa7b2ed6dc65b1647f2c81f2752735492fb460625bcabc4f335128113880417102a8380020dc9eb5a0313182bb4e0212e820b560253082b09e0182840a03b0040f44b7530149180b2771c05cc1717911e5dc070710d69cc528a5038000d6a7cb0cd2c9e81d3328443d90800d49c4090732a42c50b1f0a5074bfc1b1cd56c3a90d11a01002353066024684bf162c712531a2ef70829b195cf63135d8a192e1813d894cec5cbb06c012e048fa7a0c61ac10dbd3289e4d8c8a0472251448708cc801a4b81b05d00ba752735703034c18a5bc7d17114116433450336e08125be07ee109bdc0330d5008cc00860e00083727ad680c4c60aed38084ba082d58094c20ac278060a10280ec0103d12dd4c0500701043c0071f01a9180b2771c000c0c8710d69cc5297305c5e44797701c2940e00035a9f2c313f0228a24426a2e805c350092de3e8b88a00da4113e8c1b0e059a503989c0b09f01f4866bc9d9b92825651f94a7084dee01986a8046600430700041b93d6b40626305769c0425d0416ac04a6105613c030508140760081e896ea6028b982e2f223cbb80e0e21ac5281c0006b5230160c49ecf51ab458c5cbcaaf32050c70f1f01adfc155bb1612d823b4a0731381613e03e90cd79412b28fca53540233002193b3720e00083727ad680c4c60aed38084ba082d58094c20ac0ec0103d12dd4c0509e0182840a17701c1c4358a5038000d6a46b0e05827a7d182e1c29d872f370c58b7f0552f819dbb160d49454b608e9100b34a0729045b44e0584f80fa4335e4ecdc9412b2c792db1661c91ca980607092406a3f29450c70b54023300218380020dc9eb5a0313182bb4e0212e820b560253082b09e0182840a03b0040f44b7530141c4358a5038000d6f1f01a19c9d0078b41d89ea886ac049aa0119842766003bb8e17ee2820716461c484bb2693ac89b84ec18d3a83a4f20d83500927e13c368302825658f25b6203953d99148e54c03038e3c0513e81e48278c1b00170e14dbf82a6fa419bd8356f2251a282907271ee1889b760dedc98eb6e102da89b9620a01d80228a00d1f94a2863841e896ea6029398a50e21ac5281c0006b45081400c42ce7909247050bed192e684013107056434468040080240a31003a43c0000701000c0c80035a2878f01400c4242c90b5fa43446b0f04c0100200701104c5c10f00145c6021301600c0c800e3cc44041064200986ed2a3ec8380d32249e8351ed922314b92e38a0bec9928dc613b6588d4c3024e383fb572917284f55f36131c0c24202cd6cbe2451244ec3255615b148192110f6d38085271032e83631f36f6fc1258f1dce0c10c8a04721c2317402e5c45e4813fd610f4b1410082caa42b0db09cafc1824892406a413c684c0580400801c041412b28fca516f25b1f4fed802e89e8312470849d41d37d20d6e4c727906c0240a0360020e4e39450060ec0138123f6f4c7b4d1b12e4cbb490d12d4c6b450532c4141ab05650c7083d12dd4c052af3201a80486d060c400ea7d03ce1c29dc3112dfc155bb06edec1adb7080de44a5b51365cc1717911e5dc070710d600c0c8a5038000d68a1e3c41c1580727e66c9e8d28a27de269c0aa879aa81e56305fd8a0808386560c12420c01884859,
0x100e1b00489e019c7c07803032c980910d01043c00004008e200a0710d6000b88010904fcb283600314c2c0390ea904d755a0a55716a35405f6402648d11d2c46b3112fb054e790a378c546bcb52f76e08337c10f2005e31307b2cc65db606ade8b414103bd4c029ad0060ec0103d026d4c0d31e036c80089aa01a01002519016278060710d6e200a10f0004340406c0129f0038002e291c01844ea60158f01b6a60680014103a1f53e007b1e0680035303408e4581c0005d40e09a0d8025c381a00163c0d0270d8025c381a00122c0e17342002c0051901614ee181d000e1c0d13b64c04b8f80f008010048106340610781c00041c0801a42602d0581e41e0710681f000840058b113c0325f01d00170c0ea39a4c0700020f0388e29301c0008340fa37a4c0700020b03c144d500d63c06c004be03ac5c020048460718f01b0014980e0a721e0008680800108c0e180e3e03cd500d0080100031e0361facb00a4f801c0035a014387a980507a04c0014302c2378f80f0120400010d0100100380800606404810000010020f735a00cbc88f56201fa98050009f00394aea60140023f02a25ba98050000f409802ea60140003b0043419001163406087800638040000090200178f80f001d4c0280be3e03c002130160038f80f00043c00008e3e03c000070100b6630163540340032602406e600123540340032002236a5e0103540340031c02003cd500d001c7c0781534a074d181c35a00cd781334e078d480d0006a8068090e21ac358110001b004820b88050003880281766001200069c0f05c980048001a503a1a65d00d0006a406850974034001a3038628d680335e04c4f00c000c680c01113c0300006b02215c4f00c0013180b05513c030005c402810c4f00c0013000911d13c030004bc0201044f00c0012e80680c14a0705080d0002780605a35a00c000a101a4bc0181935a00c0059601427cd6803000ac40387caa62118b02627401cb881f27a088a083c27e0b2258318ae1aa2783968e425a988a696220360090d60453e00d48c0581c00106e4f5ad0186ac049a701098c15e610569741044f00c142050a18e107a258a280307600ba980a0e21ac5281c0006b4018172e2238ba8462de2324604a90c085c1024b7c0fdc4020b88154b982e2f223cbb80e00027c3581100e4fc7d13b7244f4ab96e2749d831a7b3d4c5c08a795c89d571d8601a5040f14500650c7083d12dd4c053880417102a89e0182840a24602c5e4478710d69cc528a5038000d6a7c01a2c25b047b740a9a50846fc5e6a907c0700041b93d6b40626305769c0425d0416ac04a6105613c030508140760081e896ea6029230160e21ac5281c0006b6c3b170226f18a9e96265d4858a1b0a626c18988363983600921a234020046fa419bd8354f418c35821012096dc97bb6e32d3c9b190e119930df9681a25903e2e805d3a939ac4319a407468c0c4b79578be1ea260d28940889e007276098b881f62e1f2a98846960749f8114ee380a2803286385c1024b7c0fc1c00106e4f5ad01898c15da7010974105ab0129841584f00c1420501d80207a25ba980a00e02087800e3e035230162820783886b006065398a52e60b8bc88f2ee0385281c0006b53e58601a09c3600970e14c35821b862c64502390e11a5f0332e805da90752de59ead0526f22518f16db6a3c1930df6342a658029ac431aab0e868820e2f8d38a61922404e704092df03f71417ee309c0700041b93d6b40626305769c0425d0416ac04a6105613c030508140760081e896ea602b8f80d48c0583886b2e60b8bc88f2ee0380181914a070001ad62c5c09d8261171343a13a00ed243413d0452d4bdc4b0636e08334707cdf043cb31961b004db606a1ac2537a2d123447480178514019431c2e20105c40aa0e00083727ad680c4c60aed38084ba082d58094c20ac278060a10280ec0103d12dd4c05071,
0x80621e0008381021a02085801212008000003a5074008002160047e419004000848022fe010023190020020e801100010023150040020c80245c6a806cb90020018c8011ae6a806cb50040018a802328278065bc0020025c8012f6278065b80040025a80223ee0000800b780048337c004002dc00222a1b004c84002001c000110e1b004c80004001be0022d45b800800908004cf96e0020024000202e5dc071750385e44797305c5c4008002dc004be0360029154483928e4f46793b41a91c01b7f0556ec584b608ac589e10909a428de4170a8c546bb1307b2d4bdcb3196d5017db820d6d81ad90098df043b7a2d1234474801785040e94302c8fc0ab5a0140f409f5300a0ec0131a0306a806a7c]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_3 : ¬ FormulaSat F_3 :=
  checkW_sound F_3 c_K_3 11 c_P_3 (by decide +kernel)

theorem lower_3 : ∀ t : ℕ, HasCircuitSize 4 f_3 t → 5 ≤ t :=
  size_of_unsat2 4 4 f_3 (List.range 16) (by decide) unsat_3

def F_4 : List (List Nat) := enc2 4 4 (rowFun 4 f_4) (List.range 16)

def c_Kw_4 : List Nat := [
0x1000000000000000000000000000000000000000000000000000000000000000050000000000000000000000000000144000000000000000000000000000013c0000000000000000000000000000d00000000000000143800000000130000000000000050c000000000000000000000000000000000000000000001e80000000000000000000a140017c02c000eb800508a0c00282000000151d6000000ea800000a04000000004000000000000000000000000000000f200000000000000000005000000003f00000000000000000000004fe0004927e4fa0013e0004f60013d0000009e400000000750e99d23a200000000000000000000000000000000000000000000000000000005ec00278000000e80000000000000000000000000000000bd0670002a80017900073c000002680013b8004ec000000001529d47fa742f0000000000000000000000000000000000000001770009cce70000009c8001cd07c7302c0784e235d380000685d82b9334de2a000000000001371cb00000000175000000990004da000000004d8000000fe0004c400000000000000002e89ad35000394724e41c70009a4002684ce99932800000000000000000000000000000000000000000000d60000013200000000000000000000000000003f5319c64c49840026038a000e225f4bc00053a5d2600000000000000000000000000000000004bce1a5c0005cc0025b0cc1952d0914b200012a580005c800000000708000000000000000000000000000000000000d54ae958002554a8000e08000000000000000094d292514a000000000000000000000000000000049e938e024d000000000000000012612e496928002491a80000000014c00000000000001242470000007e000000000000562e25c0df80025a190b7a4600000000000000000df245488000001bd000000960002dc4acde1bb0004a80016d03e5b0948000000000000000000000000000000000000000000000000000000000000000000000000012180000013921128000000000000000000000000000120800000000000000000000000c00011000000000000000900000002a8001a600069000000000001270349003b80024c000000000006e800000000000dc8000000000000011e0000003a000344b596a2d213400063000494058fb0521d91f8d047c0011e88e02233c469b82d03391e167000000000cd476330000000000000000000032c26000000000000001f40000000014a0711d0f9194000000002480000008c0586dc7c1661ee3247b0f50008e40006236c8e11ba3646a00000000000000000000000000000000000000000000000000000000011a233000000b292300000000000000001190000000011880000022c00122000184001b50006d0909b33648c000000000000b21b11908bc000000000000022e000000000000000011680045858c7a22b2402280016245431c449611485807980000057c3a8a3452289142270000000015e000000001b00000000000000047c000001e40000000044c894aea240000003a0000005707885435e318d711e00088c00222442880d68000000000000000000000000000000000000000010f800000000780a1000000000000000000000043c6b10e8c54382200000000086cd58ef434000002191408610ba160000000000000000000000000000d5215000180000c43520a0618182b6000d41a7184090770c100000000000000850ad0000000000000034c000000004268480021113e0000015923a5608e1570000008d9a5348000000000000000000000000000000420558d189e00083c00000000001070ed2aa3000000041a688000002a83b0000000000010620b342000001a00002743984b0a6078a999f1d61284e0390000000019e2340000020a33a8240019c4105485f8000004647511833609c080170320480480800801c0280e,
0x117c0000000000000000000000c3c00000000000000000000000000000000000000000000000002a20000000000000000000000c380030d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030c32e000000000000000000000000000000000000000000000000000000054000000000000000000000000000000000000000000000000000000003920529e5385ea0400000101996616c28ca9940000018480061000000000000000000000000000020232653583b0617800000000000000000000000cd82b04606c0980b000004540000000000000000000000000005febf97e8005f8bec002fa00000000000000000000003242ed7caf85eebd8218ba1d22e4742f55e880579af2400bc4001ff32200000000000000000230921202104122839c730e510e5305c2f03fc7f400000000000001903f87ecfd1131c838c389f916ebbca5aee006bb40a80031e3881c1125d8bac8880d5d4ba574000000b9d732e55c8000002e3026008050000005280300101e0000001b5c400170800000000000000000000000000000000000000000002e0000000000000000016f800000000000005bc00000000000000002dd00000000000000b7000000000000002db00000000000000b6800000000000002d95b0000000005ae0016b0000000016aad400000000000000b4c00000000b4968800000001681f859eb3966acc10c000002cb0000000014910a00000000000000000000000000000000000000000000000002ca000000880000000004d8e100000000000000000002c9590000000001c00000000016c0c84d000000b1c0000000017c1b80021e0000005e0621c0000003ee00000000000000000003ec1bc000002900000000016a0741b000000210000000000880a000060000000b404211c00000000b180000058a51c870000000006f80000020c232c400000000099000000410401660000000005eb0c0009807ab080000010200000000582379600003ea0000000000000000000000000000000000000000000000000000000000a300057e0015f145000000000000000000000057aaf0000000dc00000000100174c70000004340018d000aecfa0005740000005c1647cc001f200000000000000ae4000000007c400000162000f80000004304bab80000b95b89600016c4a8000fe0015b02d0787bcf710b00000000000288428000000000015a800000424a1ab4000630001ed000000580943d8000f5800126acc001422100015905206a000000005625055800000000000000000000000000000000000000000000000000000002af0000006e800000001571070000000000000000000000000ab400000280ab1558003161f800000000629552a9550a9c9f8003120015306d1b8a94002a400000000000000000000000000000000027ca8d510003102bc2d0000002b950aa00001f41029f1b661d4f03b08a418001ea53a000000003d26180000000000000000000000f40000000000029c000a6c828da3ce0000000030aa68001e6000000001043ca0000000015a000f20000000000000000000000000000000000000000000000000000000299000a606ca973c6000c21e252c0000000000000000000000a540013d3c2a50f00003be40c00293000a4948800000409481de278000000ac51e0000028e3ba000000000000014680000077146000306000000003b660836051276768c09800001f03597f0561649d06a0f600000139000000000000004e0000000007654580051400000000000000ec17e000a24be937000000000000d24d86c000000000808ab0000009a8000000000000000000000000,
0x200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000189207622c400000000000000000000001030000000000000000000000000000000000000000000000000045ccd19900000000000000000000000006600000000000000000000000000000000000000000000000116]

noncomputable def c_K_4 : List Nat := unpack 11 c_Kw_4

def c_P_4 : List Nat := [
0x1392018359ea0da7be3e95c90c8ad889d7634a2e0a0be83e2703794a0001c1bcb822ee41c049c802c83cfda0d3f482cfca1300a0038f21021a71c8920e02c0243420d1c682c7141323084c02800e3c8418710b29801c8591a212690839a386278c0100d00aa41968616426ce4c8dd91a630360060d61448698f8f64000494ca50920bb0112ea6b9c488f982264b99b02e26b5c188e9761b8b799270218a5c8352f26453c9d34ee7493a9d14e6742ce9c672a4a66688570c49a5f10e6fc2365b02f6f432a590de6f0292580980e21c45203200e03887800a6893d098050de528bd99356466bdda9975ab35d7ace766b41ddad4790ac9da2d176cb49de2d50006bdbbf1e4224000306d3181ac28c8c3651ecd706f294001bb8707105d4d70060da2543585190828e3d8c50de528003770e0e00b99b000c1b4f786b0a32188fc7b35a1bca50006ee1c1c117135a018368950d6146420f28f64743794a000ddc383802de6481327d3229ec5d27f4fde1c880000e09c93a2764f05e4c8807216460848e920e45e090d721a63c0200d0125300190061c14c0380e21e0028b96d0006bf8f2118f65dc800060d67c4368959166c2420c663e7758c05084454e0e84a21801c8394c21264885a010e21c5c08629720d5c312697c438520324164ae8c9bc41a90e8d9bd41e18e8f92c0de529ddad456466bdda99768b44001af21c844bb80929801c8695320e53084992216806119dd01003401900a2e5b50801641e94906a51416940028aca6893d9686163c6c18b0a26244798815c61c14cbb0112f2a010980521e0000380ee3e9fd3c9c94ee7213a9c74e6718ba9ae2e6314b89ad2de4764cabf9147c64110a8fc62e3e1eaafcac63d0510d401836ac02f664c3794a000ddc383796f6dfdc3b94b3a7180390b09241ca610932506cbf00801a00c8010d3f745c9500701c43c00000e3cc3d8b80441483107a5200e424ce10729905cec00801a00c8010d3f442c71d1737601c0710f0000038f30f6260110520d4a275e0a0be01003483007006400869f9216388849f8a2e6e80380e21e0000071e61ec440220b4a005908a5241e94506a5041693c00212a6893c1327d3229ec5d27338c9d4e3a773909e4e4a7f4fde1c880000e15fcbca803229f0131780229ec7097706fe1c8827f4fc5ecc98000e05b8b81722e89c93a2764f1c7d3f99a562c1157b0355ac0955b01552c0153aff35cc195aaccf76a67c3910000ac8cd2e5f0e4400027f4fcb93c39100005ecc9ae3f0e4400006f294060d48f634ec24d299434664e5702e14800c5085d13e086e1285b7aa095619a556a0154a7f54e9f957aec35605158aed35a00b8f00c566bb8d794aea4440d8acb7567dc51ac2776b51da2d156ab3000787220060d38c834a650d199395c0b85200313e178508b3352bfae2a86b74a00d794a35a008d5814e3c033a911054e9f954a7f362b2dd59f7146b09de2d5766b43dda99001e1d55a800306947a9a33272b8170a400627c108a11046a57e9a75f76f540db64fe6bca51ad0046ac0a71e019d48882a74fc6c565bab3ee28d613b45a2ebd677bb532003c3aa94fe0ba578f414800cd101813e2d050881352bf0d3afa34abe6dfa84b689f8d794a35a008d5814e3c033a91107567dc51ac2362b2ddb2d275ab37dda99001e1d53a7e5c18a159000790ac96fe28564001e12d85bd8a159000780b5d6ee28564001df2d65b98a159000778b556de28564001ddad45b58a159000770b4d6ce28564001db2d25af8a159000768b456ae28564001d9ad05a78a159000762b3d69628564001d7ace5a18a15900075ab34fbe28564001d59f75d3eed4c80056ab31747bb532000d8acb5cfeed4c800146b0970fbb532003142b259988965b0e26b89566806034d094ce2759dc780603a292dd9596293efd488806e5c4ea9617865d42897361b59f87568e1f5a98856b62b5b0003dda99,
0x127e08ea983a89e1101c004076024a280149204ba980c001c7884b17284d35a50362800f11a02248c03c1ea0348a121218474821051f8404920480075201250d1496d42005a8b0d741a1c2098e92108d5079704166fa0e97fa4260109805001c780430f00ac60b691721226e090aa8344e00031761e438860034340101c9e707a612251a588e46c0034268c0e81b13d3500209d89e27e08e248d989e1101c00407a164a19a827a05c003446940e8a234d6300d8a045131c0209d85f27e6a8a19a828209c9e8178a42ba2c13e8a007c0014469ad55a7b1806e5940534d2c26b00c48512c6bc191a71a268c2638002a2941a9a90ea69467cc006d2e80e5bc0432e0099b1597eed4cab2334ed168bbc5aaed9690003541c4bc89f2b6a0d8c8fa55c6565c83514800c4f96514225ede17bb64245c02b76ec24a42a298f656d2300f69a07da190348a44d218e64823951f8e48b086a2882788e470a011807a53524812ea6639da2d1146b09d59f7564668000030e25e41b9ab2306d1aa2a791a636ae25f71019d900d2b8817a60036564669de2d50001c4bc8373571652389f2ca6058d0d083e2725d01c20c01c4f165216531878aa82645d0885521a12a9007b8381a98c23621e0038f8142128d1db2d200000c3897906e6aca011800e42c8c10722e0008710821904c8b807216460839178242a98716521a12a0e23513e04e5c82821e0038f8142128d1da2d100000c3897906e6aca031846c020a195827e55c9e91b27655a2310368456e3d0926ee246d989714000c5282e95e594a2801ea66395919a7567dc51ac20001c4bc8373565004f30e2ca63c860070121408585220e54887800001c78843188388d4e3a1131e0038f00821a63c041432b05048e13f2ae4f48d93b2ad11881b422b71e8493771236cc4b8a000627c098a505d2e4144af2cac643530f1550740ec131d251400f5331cac8cd3ab3ee28d613b45a2000018712f20dcd5909468044bca382ee184baa372e68d8b8a352de8d0bd993000cb5b0c9845a00c5094614a2165a0cb9985ad8a1376582b29a24f4260178f814146b09d8acf790ac8001ab83227802a2b01a014ec8030d40000341c0114818ca0229e4e8041430805047213f16e4f4fe945003d4c06000e3c4252323f40203d23a6848a99d21a664829951fa6400092196d683f6018368b10d6252450c790a5803794a000e19c08702ea7e80306b1281b4a14852bf1f87886f294001bd3810e05c4fc8060d67cc3683b91a6c6410a10de5280037e7121c0b99f800c1aca206d12724c9147c0e61bca50006f0e3c3816f3e201c869532161248499d20e46611a8e8361ea0c9370004398a31663c014a9818352494d38cd34a3e4d19233563de5f83096e082598459620fe5783c362b2dddad4766b41d7ace75ab35d59f7000c3cd71ac1427bcc8a795f09dd7ba755ec9cd7af87220000381793229ed5719561c594d501835a7a8d48f634e320d28f53463d25702e362b2dd59f70006bad90a53d49f1582026846da5702e7567dc005b214a6b4f51d6560809a6924358060d4b0a34a650520033563e84f81334e8f8d1a3d5529e556a7a14225cd8acb146b09da2d17567dc0031935d6cedecb8328018368950d6145c08626ec22c388719720d65702e1480c83794a768b45d59f7f76a655919a0011ea429af3ba01c858e22127e087800001c788310c41675c7490800f0486b90b22545c9510f0000038f1062180218780541e725290051aec585130e0a72088547a0a21a80306d39349123d172548380b20d37682c5b009391080d041c2a504c8b80701c84c0286f294001bb8706f2dedbfb80704e10bbf1e42041cdda5100a35d8911e61c14e3f18b8f4144350060da72692246a2e6ec0380e0de528003770e0dedc03842efc7a0941d8420210520d37603401a8c00a5fd8ea2d63231a44ab890a254003807085dc0341d8420229286d,
0x12ea6300390d41c425051073410a54ac213b843c00324480c70dc71f0292f0facc458ef016bbb85a60000489f2146acab8112ea8a0b8a272de898bd9930005d8bc1729065580413f1884ec6014104e4f40bc5a0fb138f4c5003e001a5b4d6ae510a1037236020a091c27e55c9e91b88c40c9d95606c0101c9408c86b0a1a2928a0041d8096c25b1a423a6846d81ea04ea6008d601834e320d594e99a2165a2c595c0b8d798b346598d2a3b35259cd8acb790ac9d8acf7567dc0000996e2948180407236c1b81f6a60662b09f8a209e5f8302808f41ea37696040500036988d8d624614a0bd3e0264f6108388bc4f22e53b8e84e639d3a8b8076024a28012868a7a980ce3e0de3d0f062e5fa0d0496321ae0e052776b5051ac2766b413fa7ef0e440000092eec3c8589e96c5f80390933842c24c173b106cbf31223cc585147e3172088506a00c1b4c610d38e8448010f00041ce471f06e5d80897535c5c4d69733605bcc938911ee0c473810c4df846b7a194de0523761165e4c8cc11332ec374b906b2d817cb21bd2c04c4ae05c1c4388a40641bca517b326ef16abb65a4ed168bb35a0ebd673ad59aeacfbfbb532ac8cd0000126bcc580407aa701b903898566239560000e81c3436924ecab0072168308481d848a4a0e0506426cd8c8c691a6324289520e721bc0a49602608780021a71d08900e3e0dcbb0112de648ba9ae71223e608992e66c1c08629720d4b89ad70623a5d86e6ec22e5702e2f2644388711480c8bd99356466bdda997567dddb2d2768b45de2d575ab340000935e1b4c60082828849fa2027a87c9d9ac000510a1464358644bc0112e26b4b99b02de648ba9ae0e21c4bba4772a4a5bc0a4706239c31266f4329c086271223dbf08d6ec22cd70183523d8d38c834a3d4d18f435653a668859822665f10e9761ba5c83596c0be590de9602625702e148918d6a436c0501a793d8c86b22985f2740209e817684796280adaae4baa51c0aaa1952323e0700101ba3d63676d8c86b83c67e0e05261c1a08500782645c8799e21a3a88489b20e0e38f81a8340a80385807a8dca1a2928a007a99490766189fa382f664cd8acb790ac9de2d5776b51db2d2768b45d9ad075eb39d6acd7567dc00009694d34a031647a71ace2784f80993d8420e22f13c8b94ee3a13a8b84e639d3fa7ef0e440000096c2dddbfb7b70ede5ca17748e060d38d1346130d58283521d4d28cf9800da5d01c97004c4f0031427bcd7832362b2dde2d576cb49da2d1146b0bdda995646680030f6306b05224600627c0e0a107829417cbb0732b815cb719c28d613b65a4eacfbbb35a0001a534369c6b5218082766589eb0b000510a113e281c7885a4647c6589d00848e1949e817aa81f22801f000510a134d27c5038f10b6300dd1e807216148868ea21226c8383883a1ae0d02a21e0018c06562e0938f91148c03d22864aa6416aa07c06c0101c8444862192094b47e2de270234920481ea372868a4a2801ea65241d986000025a534d27e8e00413f1845046093d1da4ec604510b31386d000288509a534d07a8dc0306b0b41b483b8002addc48dbc1076cc4b8a000627c09cb90156241e86f294ac8cd3b45a2eacfb8a35840003827d35a2923db4c46c0912300faa64152188647e2de2702327c0209da3648a1912089028209c9e817aa81f22801f06c8d0a280149204ba980c14a0be5b8ce766b400071e284c5cd6b4a212c441e34d4680fc5000396006c4f81c68879a5d839a98351a78ae48c53e2985f890279d6acd146b09db2d2001c78a11ad148425888372768d81224601f54c1d2452260e00203d1b490c732411ca8fc7244f1825011a03b012924097530180038f10962e509a6b4a06c8d00413f1844f47693b1811442cc4e1b40f11a145003d4c06000e3c4258b94269ad281b1404681912200faa82b520aef8a205c9e00827653d1fa0148e09121971,
0x1768b45d9ad0146b0bdda99000024d6b1862c6a8a017e2ac5e4af1731472083f48512c000bb34a6fce04389c00225bc399731431f449c830761b00306b0b5624db1753f45c4fca7b3665e4c8943453d4c011772fc428039070710681530e0d104c8b90f0e44240e90d0950702837907d6d440b7b0f16dc4137f0536ec59b8704b70c2eb8002b6f041cb9014d351eb4b020280018a505f2dccf97b3261bca52b2334ed1688a3584ecd683bb5a8ebd673ad59a000049ad630c584f14048e1c0db30c2740213b02627a5409f8bd4e6640b70112e66d53e83d4f21dd3a8d628a004bc9914fe9fbc39102f664c007522845d8a034c48e1c13d1702e9624db0264eebc539af04fe9fbc39100001c13d2744f09f0b99b547a5048b34c0145c808cb81065d4639711e25bc39dbd02b22cf947f5671f4f5b810b41a80327d4d41b4a0d890af6387f5824d96009857e4d3d4c013102fb05503b1251505d04b1e27708c759772fc428039070710681530e0d104c8b90f0e44240e90d0950702834b020d0c15caf078ddc48db312ede41f5b5102dec3c5b7104e1c12dc30ba280018a505f2dccf9793225ecc9bb45a2ac8cd06f294eed6a0a3584ecd683af59ceb566bab3ee000049ad630c584f0704f66cd1f14113e4fc11a4738115c6dc4f08952cce14500250d14f53005c7c0d007274c383441322e428039070710681510d0944240e90f0e50702834b020d4c0ccbf060280018a505f2dccfbbb5a828d613b35a0000049ad630c584f03933800c5290314208051ac2766b400000913d2dccf82c0d801ac30330d67d13e0269326d53d8420e22f13c8b94ee3a13a8b84e639cbb18c6fe0a6dd84696c041a523d2826801c00407a0d01b9657284d1b001e6a8151a703969802ae8148998212600369740725c013076026321ac2868a4a2801ea6009969e48604688500720e0e20d02a21a1288481d21e1ca0e0500de5293fa7ef0e4415919a766b41e42b2778b55db2d2768b440000935ac618b1aa13e6300306d20e1acfa47a1e1264da8711785d8c637f0536ec234b6020d291e941340ddc48b94268d30055b3583740a44b8026278018a10786ac940a510b2b81583d069330b63423cad80a046435850d14945003d4c0130e0d104c8bb2d3c90c08d10a00e41c1c41a0544342510903a43c3941c0a01bca52b2334ecd683ab3eef21593b45a228d610000126b58c316a960e4ce1562e628e4107e90a258bc95b0e0631c0015b780855919a768b440000935ac618b1aa13edf8bb18c3385d4c6143453d4c0171f03401c9d31b3b7078cfb1e27708c75b275310a8aa90a00e41c1c41a0544342510903a43c3941c0a0000049ad630c58d509f6fc5d83818c0ca91807d5415a91489a431cc90472a3f1c914413a49024003a934d078c601c941340044b89642de2264914490c42c350060da670b99f87041e6df0b471019ee205e71c13ee509a2f2644bd9930de5295919a784b61de2d576cb480000935a6a84ff1e62cc618d3262ec1c0ba37e338044b895f2de2264202d90c2c2c4857b169c93d0bb48e672c382c55e451c0015b78085c1079b7c2d1ad04d98c3801c00406e595aa0549800d9a7039974071a600a97004c1d80907a0d1b001e998212321ac2868a4a2801ea6008bd993790ac9da2d176cb49de2d5784b615919af76a640000935a6a84ff1e62cc618d3262ec5e0ba37e2e41b4ce0112e2454b78bd4fa0cc9f0086948f49e8ef2826a49d85f8bc3722913dac6356ab92e28a004a1a292f664c00009ea4d35a7b5b62cc69930392ec5e0ba172b0c91cce0a648c2eead86c4f615da9819b100b65f86f0d801ae10250d6251c31fa90a58157914700056de0210700101b9656a81526003669c0e65d01c69802a5c0130760241e8346c007a660848c86b0a2801ea6009ddad40de5295919a790ac9da2d176cb49de2d5f76a64001ad2846a84ff1e630c7cbb070,
0x1776b51d9ad075eb39d6acd7567dc0000935ad34509a82fcd4c0cb47096d140db430560dc8e13f4700f51bcbf0612cc22cb107f2bc1e34b02028001cb733e0ec0494500250d14f530042941acb8248eed6a3af59ceb566bab3ee28d613b45a2000049ad69a2788e11721a3a88489b8241a20d02a21e001878f062e1d38fa7f2ec0453c9774ea9acb7873b1e16ec19088fa24e3d9079060ec360060d61693ba704e69bec49b82e66ccbc9912ea7e8b89f90e21c9c001570e095bf8296f61e1bc83e6ee246de083b86176dd8b3b6e20ada881b6625c5000313e04e5c80a2868a7a98022f664c3794a564669da2d1776b51d9ad075eb39d6acd7567dc51ac2000024d68a46981c8830362fcd6826c5f1400f4c44c621e4e8044570a172c2793d2a0504cc13f17ae3cf896e0225dcdb27d07a9e43ba751ac0ec04945003d4c013430572bc1e3450372c41fb7907d6d440b470972cc22b530332fc181713f2dec3c5b71045d4fd38002b6f041cb9014e1c12dc30ba5e4c8bc25b0ac8cd17b326eed6a3b45a2ebd673ad59aeacfb80035a509a60a10e05cac49b804c9ec212771d09cc73a7f4fde1c880000e09d13c27c2ee6d80390b0a44347510913641c1c41d0d643c0041a054c602bf1f1c2c5c2b27a36a9f41ea790ef6202d38002b6f041cb9014d34d4353032d1c25b45036d0c15cbf0612cc22cb107f2bc1e0a0006d2c080a53d52dccfdb34fa27c2f3770a361cf75c50ce1a8033893f01b41dc821429d4ff9af3bb21051c7b18aac8cd3b45a2eed6a3af59ceb566bab3ee28d613bc5aa1bca5787220000b98700126b5bf1b32fc0dc8e13f4700f51b83b01251400943453d4c010000126b5a5342688d19a934d3500183585c0da0ee47921904284b90112ee670ba98c2e2580b79f1714139c38256f61e1bc83e71c13dc1079b8c37ee185db6e20ada881b9443edf14714000e6384d9760e44f8316b6419a78ae2f26466180b8be2822985f0e21c9ab93b2740218b23d6fe0a4a082727a05edd91c8a007ca28012868a7a980214a0be5b8ce27e8e03794a2f664d5919a77cb59ddad475eb39d6acd784b61db2d2146b09d9ad0000024d6b4a69a0dc8e07f0d401ac98660da0ed3e0269041d13d8424f22e53b8e84ea2e1398e70de5293fa7ef0e4400037e62ed583838b2ee6700306d1621ac85c8a18f21c7986f2940003838370c5d4c60060d6510369429265923f0f10de5280007071ede8b89600225d4b01712be5ecc98002f05b8b917690a57c0414113e4ec4f4571b71246c8380084f4d4000074510a1342688d19a903c27c0d8bf00827621c9e8178b41f62801f000510a134d27c501ab8372768ba452b92e4559c38252f257ae185d6960405000396e67c4f821b7a055c08729041f8bb8bc564669ddad4146b09da2d1000024d68a46fc1c43900827617ca082727a05e290ae8a007c9fa38696041a703969802a5b8469740725c01313c00c508b328a004a1a29ea6009d9ad076cb49da2d1146b080000935a0dc525bb23804e5c80a13c67da696196c040bc1566947024107e2ee2f0b98a390a259da2d1000024d6871702df83900827e85c9ea16276854001442845022b8500062841809f3eb2f83b4bd370294a71aa238c789db1d3b908c75c20416428039070710681510903a4342510f0e5070280a3584eed6a3b85a6000049ad630c58250a648c03eadaa448a44c1b00407a611218e64823951f8e48ac27e2391c2805f81c99c6a6065a182b97e0c25783c14000c5282f96e67c4f98c07602524812ea60098f13b8463ac8500720e0e20d02a21a1288481d21e1ca0e050776b51d59f7146b09d9ad0000024d6b1862c6a88e0bb48e6d93d9b30e2701c0015b7820e5c80a69a8f5579142868a7a9802e3e0680393a2ee5f88500720e0e20d02a61c1a20991721e1c88481d21a12a0e050696041bf829b762cc5000314a0be5b99f13e6315919a,
0x19265922f8a02e00449d0082de180a082727a05e4706d8a007c3600606c0103587f0720eac9866aa4091ab99f48c6741d80928a007a980c2f2644bd9930de5280071e62ee2dc790b2e41c0ba176284d341e27d6944f8b200827a3bca09a927621e2f1068a42ba2d07d06c0101c83aaa40912319d27e08e279bc07a6edad17a6ac199a7176b2c516c906db142c24992291e182438892dc57da98a86960ce4202db1e16ec382c0d80183585ab120f53e3055627581d80928a007a980c700054bc9910de5295919a0006b38f317b7ae0dc5b8f6fc42dc31720e05d8a134c3521f62d8c406c0109f008072110a08c127a3b49d8c0076024a2801001d48a134a6ae0f2279bc0a050460c563111386d000288509a535207a6ec1124601e0f42ca4509090c23a410828fc20450186508d534b066d5099b4c07b61cf75905756202d06a00c1b41dc820e8d58ce27c36c9e45ca75170924097530181bca57872200038f317632e05c4b8b6fc42c381773720101b93e0721122c9aa89c08c9f19f07a8dc1d80928a007a980c001c798b90b6aed35aab4a2846a8139402771400f8360080e41d552048918ce83b0120f51b945003d4c06000e3cc5c85b5769ad28a113e33e391218e6482394a023e28a007a980c001c78859420784f92319d00627c1b0a104130468cb619a28d613bc5aaecd6800014869cb480313e04c5084597233e590f9146b09da2d175eb38000a434a5a00b20d37e8447dd2e1b1488c120b16d0ac4ec1f138418b3b26226278018a107f2c07c3102cc83c3180905442c24d1f0d306c3d21300ac6868317119c7c0a0a50dd2e8801a719a28d613ad59aed96900000a6b25b1ab2266f108016a30a210687082a5448400741675c878004260148698f0000178f10a010839889062ce8098c028a421565c0134200584f22b41a1c20e81d830674840074164ac838bea325f20a93600e038878004260148698fe3e051da2d1000014d590a010839881662a643c00315196c7c3b317119c7c0d1aa03001c9a9a924a68c91b0f3df2fc184b528d2c41f8a00066bc190a505f2dc8009f03869cb49a52d06c565bbb5a8ec567bad59a28d617bb532ac8cd3b35a0ed96900000a6b25d10000e4243810b1c68300b20f392c3829c7a0a282ceb86a00c41cdd86d57c8448010d31e84c0290f00124919f1f06e5d8089733605d4d716f3245c4d6979322e3d2138911ee14dcb810c4de865378148dd845b7e11ae0c470710e26b80c1ab482c98ec4c75933044ccbd3ed2e41acb21bd2c04c4ae05c2900180933e284101a92ce68cb31a52d069cb489f0381bca517b3266c565bc25b0ef16abb85a6ed168baf59ceb566bab3ee28d613b35a0ed96900000a6b25d4b72001c10601621001d059d720e6ecbb0112e66c0ba9ae2de648b89ad2f2645c488f70a6e5c08626f4329bc0a46ec22dbf08d7062383887135c060d596b6582b29a24f4260148780042293907a4d21a83c85955e3e06a97a9685678803a9734a5a0d3969346598d496701267e5702e960262590de9720d65e9f69822666688514800c5082013e070bd993362b2de42b276cb4851ac2766b41de2d5770b4dda2d175eb39d6acd7567dc000053592ea5bb263b000c4f836142082608d196c334d31c814a1b851ac2778b55d9ad076cb480041900ac98d64bb3903e4d2018966114d5a2b14000c4f913346130d496a35e0c85286e362b2dd7ace146b095919af76a65db2d200106402b263592ecd31c80306ac939a519f318704b802668c261a92d46bc190a50dc6c565bc25b0ed168ab2335eed4cbb65a4001931ac9766984f91301e91489a3f1c892409000079d49232424805047200f47e7f1238242740218b23d48a4bca089fab61b22b8db28a005248122868a49fa384865c6a983a000027a934d078d281c93c480d48e39a86a6065a581068e12da281b6860ae5f83096e082598459620fe5783c,
0x1028c60144b8026ed16880035627d8b80421432851482214c5d0d06a00cc382980201a1b44ac7a3ba434c790f00001c0748418dc7d3f9760229e4e9a773a49d4e8a733a05c4d6d9d38c5d4d71733605bcc9179322e5494b8911ee189337a194de052376116df846b8311c1c4389ae030014801ad224e04bd9ab1f46a47b1a71906947a9a31e96f46880920733442cc11332f8874bb0dd2e41acb605f2c86f4b01312b81706f2945ecc99b1596ac8cd3c8564ef16abbb5a8ed9693b45a2ecd683af59ceb566bab3ee0018c8a514803d2382248a121218474821051f8402844492481228a0041d8096a48fc1ea04694339b096cea600a5b02f97c43a66885790ac9ddad4766b40000a535a4482814118315951c4e3d20d802039281190d60006c0d2c1e353074510a11120c46b8bd4b906ae000abb45a2ac8cd000b7ac64528d10306b4081af4786ac461a71a268c261a90ea69467cb708d3001b4ba0392e009dba0526c565bb35a0ef16abb65a4ed168ab23340018bb7f69627c6782248c03c1ea9e48a121218474821051f84089c69d24812001d498bb4b28638c1124601e0f42ca4509090c23a410828fc20450186508b234c07ad2c19a7c04c9ccff1700225d479c8633e9e43ba751ad62016a7b0ac9dc53c852bf61c1616f23a1b00338e09ee28273820f21accedca1357185adbe168278019a72d2694b41af064294ca179322924097530196f0bdb160f4010068030f74842aa1002c83c8920d1c682c7121300a02435c1c0a401c0741a0929fd3f7872205ecc986f294ac8cd3c25b0ef96b3b65a428d617bb532000381762e5c7885b81140c65bf0e22c80f51b945003d4c060000e05d8b971e216c5dc5b8f2e89f5a534d2845901124601e0f42ca4509090c23a410828fc20450186508d5356016d502a1ac0306ac3b4bf0ded301eb4b06770812a7c04ce18fd2734e25d008d8a1605c48fa49025d4c0631e15749852cc006d308189a90eb2e0099a30992e80e3820f36f85a27714e9ec2b3160f4010068030f74842aa1002c83c8920d1c682c7121300a02435c1c0a401c0741a0929d46b2790ef62016c852be1b00306b33a5e4c89b1596eed6a2b23349fd3f17b3261bca53b65a4ed168bbe5acef16a8000e05d8b971e216e058c9ae3486984f96eb0d218cf8060d642c3691d90e2243794a0001c0bb172e3c42d8cb7e7176f5c196f23a234d717a96c0bdd9ad0000c65bf5bd14a650ca5b23d52e41abb45a20018cdbd14a6b8bd0112ea7e8b89f970e095bd878b86176db8822f2644bd993564669ddad475eb38000702ec5c9c096e142554ca5b23d52e41a8a400627cbd0a11036d01f1af3bade049c841e51f039c7b23ac583d41a092c98f142a2aac785580401a00c3dd210aa01c0752614a8400b20f22402435c1c0a483471a0b1c484c02bb45a228d613ad59aac8cd0000e05d98c972e3c42dbf38bb7ae0c3696f23a0881eaae48c03e2f21e48a121218474821051f84028467dad17a6960cd3e0264ea73ecb14571c13ee509a49204ba980c4ee29d3d856b0e0b2499224e66413c9cdb142c2438894fe9f95919a784b63c39100001c0bb172e3c42d8bb2763edf9c5dbd7061b4b789f2f45901ea3769867ca2801ea6030baa238f81ccd79dd9083ca3d91d71c13ee509a564669e12d80001c0bb172e3c42d8bb1f6fce2edeb832de27d3eb4a28467c37cbe0ed708129aa030e18d49ad014694679a90eb2e0099a30992e80e1a71a33001b38e09f7284d3bb5a8ac8cd1b1596f096c3bc5aaed9693b45a2000381762e5c7885b1763edf9c5dbd7066b84f94269867c4496e2bf21885c84128e000adbc042e083cdbe168ac8cd3b65a4ed16880013e5c8bc1760d667407a470489143255320b5503e0360080e42224310c904a5a3f16f1381193e2c80ec04a49025d4c06000e3cc5dc5b8f2165c8381742ec509a683c4fad28b217ab2c515ad906,
0x1335e1c883bb5a828d613b35a0ebd673ad59aeacfb80035ad344f27b6321c035a7c2ea2b80390934441c4ec2a1b14bcbfb262f683c3190b09284452d1f0d306c3d527156010068032f4c8854d920fee28275c61bec5c124c301691807d5320ad5cde24310d1381193e0108fcb913b0be914322411205041393d02f558c3c5215d5503e45003e9240900701c43c0021300a434c7f1f1c20248e03d46ed2c084b7040280018a522451400f53004ac8cd3be5acecd680a3584000d6b4d13c9ed8c86b284c79a783715c059069bf4169300021242083a9797f21f72c27cc709ae3d5eb5b55b65d3bd631aaf096c2b2334000d68a14f61ac1ba4764c5ec0390b1d841c5f90903b0988141c0d40018c90e218c8c0197a10c9080793e0108fcb913b0bf558c3c5215cd381ca470cb2e8a3b193976fc3ca7a2c8e0cc61740225c48327d39892409179322e1c12dc30ba0f51bb4b0212dc10145003d4c0113d02e50413c5003e904482450c95503e3b65a4ac8cd17b326ecd683bb5a8000d69420e05d9a697214364cb7037b105c00b20d0e084452a0f2e082cdf10846b49c55d21301074bfa1300a0000471e630c780296c20cd6826c5f1413188793a01172c2793f22ae3cb0145003d4c01179322dec3c5b7104f096c2b2334ebd6700035a508380a106e4f0a027c2e2418132795e89d50027339c9dcbc27f4fde1c880000e164d3e27a2ea5900306b0b81b41dc8f2432085086f2940003837e7165ccac0930d801a3e0730d6168b7155b126e1bc83eb6a205c0015b7820e5c80a0de5295919a768b45d6acd0001c0bb0a135a509a61722580881e98448c03e2395848a121218474821051f8404920480075261cd08a192a02c83c9520b374835252114960010952aa2e46c020370fa0f42cc5b357140619422c80e48da7b0ad61c1606c00c1acceb4b0205dca04b71c6c8cf031426ec409b42717f0608cc1417c0ec04f530194ac96979322abcea5bb3aac5834b8a09d7185a9733f0e2033dc40bcd30053560166b00c1a90eb2e0099a30992e80e1a52d06bc191a72d229452318301480b820e02c834b721125882d22a1300b3081886f294ef96b1b1596ac8cd7bb532ed9693b45a2ef16a800e3c0168f8706fc6a84f9071c662aaf8fc06c011230bb07a8dc1d80928a007a980c001c79571aa69ad5d911766949e81c1422c82ed2382428669ea983a89e1100071e62eab8d51766949e81c91b0ee9e01358805a9d4ba27321d214afd852865bcf8b7d1fede41f5b921b6d4594b41992c00db483d0d10825503835306a2461769f419a7b0ac9dc53d870581b00306b33a5dca00380080f41a037236d800f38e09ee2827356016e000ab4c015190d64cc1097284d5c616b30818dbc0432e0099431c6278019ab194d28670a10400ec04945003d4c062af2285e4c89733f09fd3f2b2334ec567bad59a1bca53c8564f096c3be5aced1688a3584ecd687bb5320038f31162a290d6b176441c1bf38996e38c0306b0b81b41dc8f1152083a06f2940018bb220e0df9c59772800590792d4224b10696ea547828f1394162da138bf8360e08311d00832804957216345c504e64410d900d27000558c028b8c2d6610319800dade02197004c4f00314a655579d44260158b1b7e3e05050820b767555919a77cb59de2d5768b4451ac2766b40004b70e0df9c49ab194059089bd41e910002124148328d92602c83c69a112594a148d1e2728343842534306c4d90800e82ceb90f00084c0290d31e0038f3176424280400520c474089755e45c4ff17b327e1c880002f05c8bb16e4e643957c643580d80203d29a50c718395605e0ab34a380d851697718c5cc51c991012144b4820fc0ec049450035a0fda49024001c0b956fcc5d8cb2dea41c46f0e22ee6e4b99f80002838f317632e05c4b8b6fc42c380d100e41c1c10903b0689c41c0d40080690d31e024ab80701c43c0071f,
0x14f691cd48112e2664baa052f664c007520725e0b91764f691d3e16e2826a437cbe03370812b520d8e182dd5a14d6387f3bb5a8ac8cd00035a0e44f86d4f691d8f8fe186508d64510b31941a000632511a6b6107a3a81a03c009190d60390d850cc00372f6d4c0cb6003cd5805b4c0146b00c1ab0ed2fc37dc204ae182dd5a14d6387f31e1c26bc191a52d069cb48a514930818ccc1086a43acb802668c264ba0380ec04945003d4c0671f03401c2c1b1596eed6a2b2334ed9693b45a2f21593be5adeed4c80063227c36b162149ed23b231c20d2321ac078010a198006e5ec1c9046c0079ab00b698029a281b358722588b264e362da03ea5e5fe1589d830465bc0af42229483167a98352c0130a4e2ad881a797004e5d01c9840c6660844260141d80928a007a980c41e18e8f8690080340197a21a63c0482a8360e087800e3e0680385875ab355919a790ac9df2d676cb49da2d1000c644f86d62c4293da47646c78708b296006eda03e688411bc0afa98352c013062069c0482a8360e18f8a6ab61b1a981997e1bc858e2b840958c05770c7eac402d2e80464295f2e2454b78bd4fa0cd8b856b0e0b0360066fe0a5c00150d6676dd846b780844f003142081910fc96c042af13f6946f01c00407a1662d8c48a030a270232f22e887800076027a980ce3e38452912698654bb84275ab355919a776b50bd9930de529d9ad0768b4451ac2f0e4400027b0e05c8d694206cd5d2393f13601c868ea21226c838380004388541b0701c10601621001d088a54164ac838be41e18e938aba325f20a936a3e1a40200d0065e88698f00e038878004260140071e646c598c90a63cc40041a700627c098a12592e4050a522428d613b45a2000381762e46b4a134c32a2b8b99580e2652c41cb6301958b82448c03ea99052de2f52188647e2de27023492049bf829b762cdc504eb8c37c1e9bb28a004bc8ba48224122864aa81f01b17e6a60665f8306960425b82068e12e5984568a06e5883f6860ae5783c14000c4f83114a44ba98027567dc51ac277cb59d6acd75eb39d9ad0776b53c3910564668001ad9845093da764f8d349f9052ac5dc5117360f2083f0006fc5e13b3160e265011c4f0884f8bf0380080ec0483d37651400800ea4d09a2346694d48a10362fc08c9f17e89e6f01ea372866001b97b076024a2801001d49a6b42688d19a5352646d5cc202207aab12300f8b48752284848611d2084147e10124812001d4991b572866001124601e5080424338a8fd3013f1884ec43a450c89044803d0b25041393d02f578c545a0fb5503e45003e51400a49024003a934d6ae0dcbd8272804ee2801f06c5f89f82389e6f1ab00b07a8de610df2864aae384e61e2a9c587f82645ec98a92120759197a8381a81d80928a007a98026860ae5783c68a06e5883f68e12e598456960425b8206a60665f83021e0038f8e177cb595919a776b51d9ad075eb39d6acd7567dc001ad69a2853db192181ac0193b1bf71c274c3016e2c3fb572f364c54b232f4008068052a6c7c7f315394c5c2b58f4e961536d872ea9f05706a00c1b55b3812aad24664b528cd2c084b7040d4c0ccbf060280018a5224c602b80701c43c0010d31fc7c708092385dc213be5acac8cd06f295e1c883bb5a828d613b35a0ec56780035ad36c489e4f61c0b916e15c05c9e1068a007c1b17e07a8dca1b1027e454a09992e0044ba8ae076024a2801ea6009a182b95e0f1a281b9620fda384b966115a581096e081a981997e0c05000314a448bc8ba2ee108bd993f0e441ddad4146b09d9ad075eb39d6acd7567dc001ad69a2793db190e05c8b706b4f82b811c4f0884f8bf0380080dc5734e0732e8a3b1f1fc0f51bdbf0f363cf9143622e0cc648a18e0ec04945003d4c013430572bc1e3450372c41fb470972cc22b4b0212dc103530332fc1838704b70c2e8a000629489179174ed9692b2,
0x140a9f4543521b71584f9400a163d39b1f1fc5e4c88380080ec0489e006284ca943045d4c010a52245dc2117b327e1c880a3584000d683c48e1c01b27b6941b4280e12161258c16c8361e80200d006389910a96409dac906db204324792191a6c4b905021a63c04a3d00e03887800e3e445a600a97004dc4067b88179c504eb8c2d58b824aa60e98f8fe13c00c50995286088529120700101d809ea600851ac2564669df2d6778b55da2d10006b41e2470e00d93db4a0da50028007212684858ec20e2fe1228f84c4080010e218c85918031c415d8ca5ab100b6aa89090a57d200502de3953e8e22f2645a600a97004dc0015b78085ab00b9840c44f003142654a182214a448bb84227e08e2784462e092a983a0700101d809ea600bc391077cb5851ac2564669da2d10006b41e2470e00d93db4a0da500b90501c242c71322152c602bd922f3620e671f222e000adbc042dfd5ac832ac5dc2117932361c99787220ac8cd3b45a20012387014027da6b574f6c58369724fa388cf90a35361c9931704921c79d530745d008b4b1cc5c58745102f13c7693c0a0c602bd8805b214af96f1ca6bc191a52d069cb4f1f2220e00203b013d4c0138002b6f01093f136d5805cc20621b00306b33a5e4c889e006284ca8a52245ecc986f29428d613be5acac8cd3b45a3eed4c80035a5081e2474801c0bb0364f6500b927c0a067ec393221469d8b82401271ea983a69639a438f32e8044b89af6224c240909b022bdbe8ff6f20fadc90db6a2c9910fc9683325801babc4fda41856883662d88789e302261598902789d00835e0c8d296834e5a78f91169802a5c01327e26dab00b9840c5a9aa5ab69718f8fe0700101d8098ae140a2801ea60098c057b100b64295f0d80183599d2f2645c0015b780844f003142654529122f664d5919a762b3dd6acd768b4451ac20de529df2d6f76a64001ad2840f123a400e05d81b27b2805c8b713c0a00b2c30566fe0a58b257b7611aa929d96c0415919a766b40001ad48e0e44fa7b0db139a58e60104ed8693d2a051400800ea4509239780729eca013e4f85bc7280f48a121218474821051f8402842dd24812ea6008001ad06c0f03817648c2dc5e96e22a9f45458f0b61b00338704a1accedc30de5ccfc4be032dfc14b520d96ec2355a25f2d80824401ed28de24310c904a5a3f16f1381193e0104f40b93b373140d5356016d30054c20632e009b5a09ae2033b540a8d381ccc61c17102f4c006d2e80e09e006284ca8a522451400a490240e00203b0125e4c89411c9d4c0106f294ac8cd3bb5a8ecd683be5aced168bc25b0ef16abb65a428d6100035a0d81e0702ec918a10b71c890c732411ca003a903c48c5047217e6a6065a581068e12da281b6860ae5f83096e082598459620fe5783cea6009ddad4766b41d7ace75ab35d59f70006b41b1421426540ccbf0ded48365c204b56897b863f49100797402290c4317122a904a5a3f16e4f80413b3724f40bc50354d6826b540a8d381cb8002b318704c006d2e80e5bc04251400a49025d4c01179322d30cabbb5a8ac8cd17b326f096c3bc5aaed9693b45a2000d683c0721c0bb2462845c9aba7c2dc5004f91501e90531a4338a914e15621b95789fd5627a8fcfe45f14116c43c530be92409000ea40f01ca466aed3dad93b37270d2100fab86251f9fd8b23b9228644822409e008aa82b49f8c2276568a280149204800752072918a134d280d56281aa2fe8442aa0f1a74b8c1d200f74a08080201a014a9b15395614a1b7d1ff6e486b261aac80e24b41995886e55c312d20c2c5f1df1647744c4264f004141352c7c7f16f0c09f4bcc8e0db64c54b231c251400f530044ecad13f184d502a4c006cd5805cc2062e28275c616ad6826cc61c084c0280905506c1c10f001c7c0d0070b0ac8cd3b159ef096c3be5acef16a8006326b4a10398a05e0b917613e1b58b10a,
0x176cb48000a19756f87f0b476cb48005be13e2d00e3b65a40025d09f0380d5da2d10012e452835106ed1688001432e2de083042ed168800b7827c10813768b44004b813e04c17bb35a00025b0a505e2cdd9ad0000286dd8b3040ecd680001432dc102c4762b3c000a1b723b4a33b159e00050cb51d6435d8acf00027e5adb91cc209d7ace000286db88208aebd670001432cc2289875ab34004b014a26040bad59a00050db51020fdd6acd0002865883f164eb56680013f2c6da8b205ceacfb80095c294170977567dc000a1b6625c1e3ab3ee00050caf0784d15919a000e52e88e509eac8cd00071d72c27a875646680038cb92384272b2334001c55c709c19d5919a000e22e286704aac8cd000b84e1c1287956466800382b7e1e40aab2334001c05bd02a0a55919a0016e9bf8291feac8cd000b70df46f078564668005b66f61e01f2b2334002da37907c2455919a0016c9bb89104c9fd3f0004e89e1392764f49f013018362b2c001ac34c6b8d21a23506a80c0112f664c001702e45d8ba1782dc044018a3584000520a013c00c0306f2940003806a0d80186f070194dfc14b94268e2033b8002b6ec235d02917102f5bc04227801b1636e284104b62266a80c1a92d468c264ba2006bc191a52d069cb48a5148ac8cd3b35a0f21593bc5aaed1688a35846c565fbb532003a931900acb4d60460a44280390d41a424aa1072a509d4a41d0d6000873236320246d97a0040348698f00e03887800001c7991b190080206c80407a3a81b97b6c0079ab00b69802a660849840c65c013076024a2801790ac9df2d6768b44007526326b41c09f182034019020121ac0287a84e3b20e05283412400006646c658b10b17a0e0858eb8344e21128d004034028ac62c69804a0363c86196a2289c368a12378ac622328340780101c89f69636da98c168a2f41d80928a005b001e9982101b97b6ac02e6103169802a5c013768b45df2d6790ac80000621dd493ed3535a27c3689f13e9149783d5368fd29d5b0d91246cd4d208003a927d35a0d836b446a4d281c89f052df8165bb08d61819cb6020ac8cd3b35a00013e9ad13e1b5a58db01e91c1124108290cb894213f54c1d249024003a927d35a0d83683947c0f12234a13e1e1bd108b6eb0ec113196412da31e78946949e00828227e2b8db6a63049d89e892365a28bd27e08c4f00389e11050995070010a2801ea65241d98614a4495919a75eb3851ac20001b5a527d078508d683613e095c305bb861bec70a897c0655919a776b500006d4fa6b44fb531820f9bc0afb6a2cac00fd96006d5919a75ab340006d4fa6b44fb4517a6d93c8b94ea2e0bb09b4fa0cec382c6fe0a6dd84696c043c3910564669d9ad00006b53d07013e1b4b9142072d2c4d9982800209e95027e2f4b70c027626ca2801ea6008bc991700056de0214ee29d3e833b0e0b1bf829b7611a5b010564669d9ad0768b44001ad4f41c04f86d2e45081cb4b2ec26c132790ee9d46b58805b214afa7321c9fd3f0004f45e1c086d2e49d93e1762dc3003ba7804d62016a752e9214afa7321d614a196f3e2df47fb7907d6e486db51652d0664b0036d20c2b441b3130acc4813c5e4c8b8002b6f010b8e09f7284d27714e9f419d87058dfc14dbb08d2d80827f4fcac8cd3b159eeb566bb35a0f096c3b45a2000d6a7a0e027c36972072d2cbb13b136020a08c127a3b49d8c089c3983600627e26c3599d2e67e1bf829b7611a5b010694140bb84228a004bc9910700101d80971019ee205e6ac02e6103113c00c5099528608ba980214a4483794a564669d9ad0f0e441df2d6146b09de2d50006b41e2470e00d93d8503f05c8ceb7f3da1a80306d0a161c9931704954c1d1793220e00203b012e2033dc40bc278018a132a50c11753004294891770841bca5787220ac8cd3bc5aa28d6100035a0f12387006c9eda50500225cc8b16f3305c4cc975,
0x1426014a28014920488698f0700101b91800403403935076027a980ce3e0501e94d2f0558b98c52ee14e3d0926ee246d98979041f9bf829b762cc000711426ad87004010c64560809308b5ca0e56c007ae810f9982100032d0e26b44f89e1236cc4bb7612428001c7b18a27c109722ad6f40a9792bce04e04820fc00038976148df9a50951a9534f324632c4284ac4813c4e80413f20a9f4ba9094696182b31223cc40ae4c30165041393d02ec58ca03d46f1f95a47c3d8d5cbdc5003edfc14b4b020dec3c37907cd140d83632b6ec59cb70416dc415b51032c41f8a000627c87dd11cae54404980c2cb03bc300754d12790d31e5e45d21300a43c0000701c0245e27a6109dc7471f06e29489145003d4c0100069a6b4a10712ee1589351a512834b720b16d05d0451e2724180380401a00c9c41b07001c0710f00084c0290d31e0038f00862ec4c8410a12a034019e300a2b00000800d4d618b2c0ee01c8591a212690839a3000438864300747b435006b0e5d43689fa6893d3e1b64260148780000e0393c8b94ea2e38f8372ec0901b97b6ac02da58cf9840c44f0031422cedd0296fc0eba980214a4480031769a6b4a107004808d8c08864450242094714139a7039700056e30b5974072de02113c00c508770d40183683b9041d38f8372ec0e852912000c5da69ad2841c1bf03a09d7186fb8b33930c05b572f60d8caf530045d81d00062ed34d69420e0df85087704c9ec572790ee9d46b5882e09f4332772f09cce716f0c16483fc8e0b81a80306d12ae28275c61bf30c05b572f6e1c12b7b0f0e046083632b70c2edb71042800189f075d4c010a52245e4c89730880018bb4d35a5083837e2ec0e80897518e5c47896f1e522c58c7f2852144a8002f05c8bb3806f4e18368951369ec2b0380080f41a34a04961c160372f61b00336003cd580586b33b330424c20620ec04c6435851400f530045e4c89730880018bb4d35a5083837e2ec27c1d03aaa40901c00448c2dc1ea37076024a2801ea60080031769a6b4a10702ec0d9a50240b8e282706a00d7186f86d12730c05c8f0c11f039b572f6de41f16e2aa0d8cadb5103d4c0100069a6b4a10702e45d9c08a118202dab97b98437c1b19514000c4f85eb8e13ae2867716561c49f8ea600852912000d34d69420e0df8b984402e4f00413b373140d51411c891c1213f04754c1d44f088d2c084b71940f475143300d800f35a09ad5805b540a8d3005038183330424c61c130818cc006d2e0099450026b02332c1594d127a1300a0106c8091b643c007530180038f323632d3d8b89f04626c360064f61403599d48c2dcbb914642474838e3a3c4e60d838216344b99f8356329bf8cf69433887800070305c0015b78085c4067b88179c504eb8c2d41e8ea28a0045099506e5edab00b9840c5a600a97004cbc9910e22024c22d6c007a6608435811ba980c6582b29a24f426015ca0e5ba043c0071e63202002b1713e50a5b8ca00c1acf986d077234904820e80018bb890e0df9901772280c95919af76a64000a435e0c88a7bb532001579ad2202ebc39100009ecbc8ba085e1c880002ee1c13d842173e1c880004f25dc5c8e8f0e440002772ee3a05c7872200013a97717039fc39100009ccbb8e75e7e1c880004ee5d499200f0e440002752ea4c0fff872200013a97325e643c39100001c13996f22a215e42b200133452885594f2159000143332e8111290f2159000ba027c87884790ac8004cc13e21087bc25b000050cc6b944384d3c25b0002e509f134381e12d80013184f8e0590f016b800b9027c868df77cb58000a19857186f8b577cb58005c613e2d418bbe5ac0026109f062265de2d50013045289958cef16a800143712600ff0bcef16a800b8827c2f036778b54004c013e0d82ebbb5a800050dc30ba0c1ddad40002865f8300deeed6a00013f2fee186f0dced96900097629437147,
0x1086e000adbc1072e4140a000627c231ad0ec2944c4b1192000d5b10644c61a21771425f8a192a06e595a98a868e4c5a28fd6865cda583369c5d9aa1336980f6c785bb06422c08afafe506c382cb142c2c810cb100b4360064f86da4396291a482428880d62b13c8b94ea2e1c10792ec556df0fe2de7c65d8d071c13d8d9dab9443a918fb98e49d0801664e784b99f841a1c2159a271019dc001521001ee20ffb7820d0792d416924858ec20e2fe608d29720a2951de84c409908e263236487800426014a2801ea60303887e61e7bcd78326ee246d98976f20fada8816f61e2db8826fe0a6dd8b370e096e185d21a63c0100d00a44e5b82014000c4f84614a262588c935a1d80380ee3e050001ab6200219188c1b20246d80508ccb094322086c60144cc10930818cb802643c00753019c7c0a0003566b04f8460c6838b351f0d20106c90b17ac5c118091b6c8821b4e072c60144c20632e80e4b8026278018a10ecd140d80701c43c0071f0281c43f0a51312c464800356c40d687613e1b00327c36c2785d06b1589e45ca751705d8509730ec0d8bf143254d4c0cb4b020d1c25b0f1eed0c15cbf0612dc104b308b2bc1e00701c43c007530194d127a1300bc7c0a0003561c0d6b441421d871322086c80694c21bf3007fdc709c0080690d31f71433b8b2b0024d9b893f001c0737f0536ec598052a6c5465cb51d6c7c3b4bf060c5c464b704043c0071f028000d587035a284b98760225d4b217120c9f43316f0c16483fc8e0b8e28275c61be9ec9dcc30165041393d02ec601400201a434c7b572f71400fcb8248024d434c25801c07143254d0c15b0f1ef2bc1e753018014a9b151972d475b1f0ed2fc183171192dc1010f001c7c0a06a00c1b439979322000d587035a2841b9762e42840897518e5c47896f0e65cc50c8b1631fca147d12720c1db7907d6d440b7b0f16dc4137f0536ec59b8704b70c2e8002f0284bb06d0e6471a600a0102ea5c0fa6302f0360060d62b13e1b64f22e53a8b80006ac381ad1420dc4f1771740b6c49b8700055a6924b7820e428889720a0a192a6860ad878f795e0f3a980ce3e050b98a19062898b88c96e080360060d62b0001ab0e06b4509776302f036b8a09d64c335c61bed5cbdc8f11530c21b4c014c8c6ccb81f5d4c060052a6c5465cb51d6c7c3b4bf060c5c464b704043c0071f028000d59ad1420dcbba7d0da0218c8ba1b20246db18174c88560052a6c5465cb51d6c7c3b4bf060c5c464b704043c0071f028000d58a12ee1ac56015702252de08390a2225c8280006ac509770d6c605d04e716172e30df91e22a618430006ac509770d6c88560532ec2563d0926fe0a5a58106ee245878f7b762ce5b820b6625e5783c14000c4f8ac3581f8001ab1481c43f12865a27a660840006ac389ad13e2b06c8091b60142332c250c8821b18051330424c20632e00989e0062843f10f001d4c0671f028000d58a40e26b03f11721a66c849518241a20a17d0101f8878006223e002913e3e051879ef354060d7832352494d38cd34a3e4d192314a0ba5f83096e082598459620fe5783c0001c4d60a10fc03d23a5648a95520a54a98a6a248ba4869651fa588a2a7eaaaa069a58642896700056de0839720a18c8ac0700101b918004035888f89620fc0393507a535a22252f0558b98c52ee14e3d0926ee246d98979041f9bf829b762ce3e1ec6f20fada881076024a280149204ba980ce3e050000711426ad870040101f8041434245050893d4204ecad13f184001881448a11245d02248c03ca100847e9749da19abaaa62caa86aa6d121a5b27e8524698daaea8a29aa171019da7a2cb883fe439f0982349c1079642406df0fe2828709ea1b48a98920a61a5234e5d8d08b6aaaafaab41c0598d9816ae8c1058b683e27247abb20c01dc504e216532e30df4221550696f21207661843a401ee0e06a64636487800,
0x171c13ee509a2826813d8508a02b6aa86548c2dc1c00407a0d2321ac28a005b001e9982101d80906e5edab00b9840c53e89f0d8018358232f26469a24f426017a980221e0038f81a00e1618b8240e20b1a600a97004c0009f35a5098c17690c0cc089753645c48f9731465bc791770ad234c6c873e12144b1792b6e000adbc042e083cdbe168e2033dc40bcd30054b80266ac0600013e6b4a107105815508016a407650687083a074840074164ac838bea325f20a93662205107863a3e1a4020d921a63d0980521e000858bde3e0680385862e091a600a97004ca19806ac02e61031ea60080000813e6b591b190e0050bfa111f74b86c522304c991931a2c5248a24862161a80306d13e9f0db2791729d45c17616e91c6a54d208d140dcb1028c509bc2b13b07c4e418232418b3b820f36f85a38e09f7284d0380080f41a46435851400b6003d3304203b0120dcbdb5601730818f5300443c0053449e84c02f1f03401c2c20f0c747c34b17048d30054b80260000409f35a5083810a00ac440a1324ec300ba0112e60a13a9742e26bd3e89fb0a50e409090d8018358236fa37adc8e6968331a41e8aa07053d85048c2dcbb8142de7c5bc83e6888e6da8b2700056de02171c13ee509a0700101e8348c86b0a28016c007a660840760241b97b6ac02e61031ea6008bc99121e0029a24f4260178f81a00e1618b82469802a5c01300027cd69420e001588c2a62b2c40a00827a3bc9d8a08bc372b18d564e3629797f422296938ab63e29aad86c6a60665f86fb84095c305b27e65ec71772824593c1b56b4136630e00700101d8092f264507863a3e1a53d85006e5edab00b9840c41e8348c86b0a28016c007a660844fa27e9a24f426017a980221e0038f81a00e1618b82469802a5c01300027cd69420e0016152470da9d0b98284632415e17233ae3070dc821a0004f9782ec1ac119eb0d401ac00fd0da24d3e1b68f88913c8b94ea2e000070622d15bc1770285fd088fba5c362911828562760f89c20c59d07863a3e1a4858bd0083658b82364c49d91043634341a70396300a0d604698c382610319740725c01313c00c528859985ad960778600e88698f0120305083f9603e18802ca6893d0980521e0000380ee3e050001ab0182f58b82464410d8c0286980288515735811a6103197004c4f0030e21f85294e2868a40380eea60338f8141420fe580f86200b0001ab0120308b90d336424a8c120d1050be808058c3cf78a000627c231ad0ec6bc190a51312c46490f001c7c0a000356c401600f48670d20a5e48e4b9229c247e5caae2a6aac61c1b17e2864a9a98a868e4c5a28fd6865cda58336a84cda7176b1e16ec1908b022bebf941b0e0b2c810cb142c0360064f86da4692090e588358ac4f22e53a8b871019cbb011b883fcb89602de7c4ba98c982349c704f7041e590901b9443adf0fea5234e639279763410701664e7858d9814162da1589d83e270830072165310885541a5bc8481da401ee0e06a630284b995871413ae30df98610d9188c0040348698f00e0388780042601524812ea60338f8142f26443887e61e7bcd78326ee246d98976f20fada8816f61e2db88200a44e5b8206fe0a6dd8b370e096e185d14000c4f84635a1d852898962324001ab620020160afb003f4360064f86d9a20a10d62b13c8b94ea2e0bb0ba700056de0839720a03887e6f20fada88171413ae30df98610c5000313e118d687614a262588c90006ad883226302842e48f0c01a80316e0221b4399793225ccac37f0536ec599713f2dec3c5b71045d4fd38704b70c2e8000e0285c5b812ec2e8bf1432540dcbdb53150d1c98b432e6d2c19b560ccd301ed8f0b760c8457f28361c165920db6201686c00c9f0db48f1152144406b1589e45ca75171d4c0671f0281c43f30f3de6bc193771236cc4bb7b0f16dc4137f0536ec59b8704b70c2eb8a09d7186fcc3,
0x10005dd8c86b69a0100d87269a6a052826358030500030000240c812ea600800249024007a98020005140081997e084d600c000d4c0c01096e070d600c000d2c0804b966050d600c000d1c0a01b96204cd600c000d140982b95e010d600c000d0c0200235803000753004060d580c3520a4d782534a0a8d382c3460a0001ac0180c8528260006bc12825b86090003870484965f8210006a414829b760800037f0403365b81c00069c160deb720680037d0343e6598140006941512396204c001a3050246d9809000ddc0482e95e010000a504c1745000300170c1203014000c004bf0422cc500030016ec1002014000c004b70383b4500030016e40d04514000c004b30280fc500030012c40989714000c005b30120f0500030012bc0205283a1ac8503821e6798c04a8340a98b8240e20b0a1a296981cba9802358060d184c3521d65d01c97004c4f00334e5a4d296814a024d798b010010d580c0002800190396c0bc0000914a0250d316144c3829c822151e82886a00c1b46ec980c2cb03b9760230c01d53449e5d4d71733605bcc917135a5e4c890d31e84c0290f000e5494b8911ee0431376116df846b8311c1c438f1f034008069ae03001c9d0052006a47b1a71906947a9a31e8c64521ad22533442cc11332ec374b906b2d817cae05c290021ab01800050008008141230b707a3a98c057b100b64295f2e6484b786091c1b6c98a94f4010360060d608cbb8332f26443889e6581de1803aa6893c8698f42601487800e3e0680393c6460501b97b28a005ab00b698029b001eea6008d6018714138d184c700054d4875998212e30b59840c65d01cb780865c01313c00cd396934a5a0d7832356030000a0010290021222dc0fa491452ea4c0b992fb2e73d3a00471c13ee509a4fa27c360060d608cbb8332f26443889e6581de1803a21a63e9a24f426017a980221e0038f81a00e4f1918140000204f9ad4f40100390713a424aa10b0930a8144273bf06c3d00401a00c1cb261aac80e23180cb5886e55c31355056c5f1df1647745102e4f00413b10f1689f8380084fccbd5f1f80f41a246176c5c124643585048b14340c5c86016f1132185827714f62ce6d874dc9e01338002b6f010b820f36f85a2af220d800f4cc108d502a4c006cd6826cc61c00ec049450020dcbdb4c0152e009b5601730818a7d13e1b00306b0465dc199793221c44f32c0ef0c01d10d31f4d127a1300bd4c0110f001c7c0d007278c8c0a1ab0180000409f35a9e93a0042fe83c69a110ab4b8c1d282034803d800424c6590b270060e43016e07d2383697526564cbc27604c5ccdab8002b6f010b8a09d7185a86c00c1ac119793220004f8702ec9f13d2744f00988a96e1809c8131793225ccda8007021c0bb06d4f89e93a2784ec0980306d13e1ac2e27c04d23c4527b0849e45ca771d09d45c2731cee28275c616bd4c0110f0014d127a1300bc7c0d0072780004f9ad6441c0bb83300c1b44f86b1289f0134851109ec212791729dc742751709cc739760674d127a1300a43c0071f03401c2c319028c5c1207105850cc038002b6f010f53004d30054b8026d5805cc20620000409f35ac8c0a17f41e4b5088fba5c60e951dea447680100d00a5b18f8a6ab61b1930d56344b9a9819ac4372ab13d97e1be2f8a08a617ee1025274021c305b27e65ec71774f06d53a92f2e40f8ba8f32de2264303327a05d3e89f8a02b436006aaa1953d8500d608d230b769c0e65d01c6b4136630e02f2644a09a06320501c00407a0d2321ac28a005b001e9982101d80906e5ec87800a6893d09805e3e0680385862e0903882c286601ab00b9840c7a980269802a5c0130000204f9ad6465d81990cb229d646a2f4ec300b8011700056de02171019ee205e00027cbc1764f41b53e16e2e85c81f1324ec300ba0112de7c5bc83eb6a2ca5801b688639a589b2e68a8b891f700056de021,
0x114000e6180b001718058278a00340014101a05e2800d0004f40701c0d4019ab8020009f40100b358031ab80200130c0581f6980041b0090011400697bea6009a600106c02400357004111bf820358031a60010e2010a18080005cc0519535803050003286020000360121641e0228a030d2300f6300512284848611d2084147e1038faeb698007a980249204800143010554b9a062dec3ca119506e0053e83db10169c0015b7820e5c80a0e2010500032ee003a98022f2014d600c0d40180034c0026ad919802840062d07d6ac02e610dfb8e139c58ba700056de08397202ba9802358030500032ee00038804000d301b80127cd502a4591dd3007f93c0117143394122ce24fc1722589f41ed880b44ec4393f1891683eb560173086fdc709ce2c5d38002b6f041cb90146b0060a000651400f530045e402b7f0401c4021770001a8030006980dca10010465e4029770001a80300013e01c030710081b4038000d4018399770002800197900a000368073221c4020002f20144ab4b020dfc100a504c5dc000000e201033b892197107fd912673042a35527d1647713c010504722471f84fc6213b10f578c545a0fad580f48d240c8480d291a68380b20b16c4180390b2988442aa0d2de4240ed200f7070353231b2c600d80201a0f4dd83632a014a99432549f0db31f2c6c5c3a3152bac3c7807110122c58c8307720484c7b20ee506e86c02726030b2c0ef0c01d53449e434c7a1300a43c0000701c9e45ca75171c7c1b8a00066b006145003d4c01009032d4c0c34b020d0c02387048dfc1037d034ddc048002ee0002738b0db7186fd930cd30c05a7c36c1c4403941bb26030b2c0ef0c01d10d31f4d127a1300a01c072751709e45cc8f114c8c6cb18036014a9b1f2c722c58b152bb20484b170e920c1d86c02643c0071f06e280019ac018dfc1037d034e1c12009032000bbb5603c2192100f27c0211fa0127653c840072163b0838bf84c4099108a91c1b5c504eb8c37ca082727a05d2386548a19120890b2619a6180b8a007eaa07c6ae5eda601b90a2213e1b60e2201ca0dd930185960778600e88698fa6893d098054ea2e13c8b906c6541e9bb2864a9878f08f641c0100d00a54d8f9639162c58a95d9024258b8749060ec3601321e0000380ee3e0dfa9802492048a280114000cd600c012065bf8206fa069c3824696041a9818686011bb8090005dd8c01b02ae0416dbc1076241ecb90149f0db071100e506e86c02726030b2c0ef0c01d10d31e43c0053449e84c0280701dc7c1ba751709e45c8a00066b006009032000bbc8469806c054b8106d34bddbd02ad580e3811281a80327c36c1c44947b0a6c3c0d83632a50c0a485110c6409f1f06e9d45c2791726b0060a0007d4c01377012000bb86c026034018aa00a5b40380e82606c04819001c798c30f03645c848e921e0008698f0120640071e82606cd33174351386d00201a0f0110052da91807b0e2549142424308e90420a3f08001c0710f000434c7b4b0200240cf53004924093430080038f31828605007a470449142424308e90420a3f0800f4751420acd800f34c01533088cb810774472dbd02ae544038112c1c009c8418d26030b2c0ef0c01d10d31e43c0053449e84c0280701dc7c1ba49025d4c011450026b0060a00060240c8002ee1b18c81302ae042d5bc1076241ecb9014d3409b560381a80327c36c9d45c279172280019ac018000bb86c6321c0098d782645e8b91b2125518712aa56a4e139df2846559198406e5ec0201b21e0010980521a63f8f837686013a980214000cd600c68a04da9818696041a3814012064001776321adabb4d026139c587fb8c37ec986698602c500033580300027d0d6d580e17b06c655ab00b2864aa610df61e2aae384e82645dc585c2120764788a8381a9918d90040340380e21e0008698fe3e0dfa980214000cd600c68601004819,
0x4571ac0185cc0516f01627c03871008d3000a7a00562000000000590388044fa00ac90062e80140027a0045c0d600c286020388042ee001a60012e602850003b240181b0092de02c00588000044bb8002e6028bc8052e2034b780b0005d00286091c0380016f0161fc3500671402c0059200c1703500671402c0048e01c13ae300b000e2805906358030a18080e2010a080d06c0245000327a0393e8020005c4068df]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem unsat_4 : ¬ FormulaSat F_4 :=
  checkW_sound F_4 c_K_4 11 c_P_4 (by decide +kernel)

theorem lower_4 : ∀ t : ℕ, HasCircuitSize 4 f_4 t → 5 ≤ t :=
  size_of_unsat2 4 4 f_4 (List.range 16) (by decide) unsat_4

theorem eq_2_0_0 : (fun x : Fin 4 → Bool => f_2 (insertBit ⟨0, by omega⟩ false x)) = f_3 := by
  funext x
  revert x
  decide +kernel

theorem eq_2_0_1 : (fun x : Fin 4 → Bool => f_2 (insertBit ⟨0, by omega⟩ true x)) = f_4 := by
  funext x
  revert x
  decide +kernel

theorem eq_1_0_1 : (fun x : Fin 5 → Bool => f_1 (insertBit ⟨0, by omega⟩ true x)) = f_2 := by
  funext x
  revert x
  decide +kernel

theorem eq_5_0_1 : (fun x : Fin 5 → Bool => f_5 (insertBit ⟨0, by omega⟩ true x)) = f_2 := by
  funext x
  revert x
  decide +kernel

theorem eq_0_0_0 : (fun x : Fin 6 → Bool => f_0 (insertBit ⟨0, by omega⟩ false x)) = f_1 := by
  funext x
  revert x
  decide +kernel

theorem eq_0_0_1 : (fun x : Fin 6 → Bool => f_0 (insertBit ⟨0, by omega⟩ true x)) = f_5 := by
  funext x
  revert x
  decide +kernel

theorem lower_2 : ∀ t : ℕ, HasCircuitSize 5 f_2 t → 7 ≤ t := by
  exact size_ge_add_two_of_restrict f_2 ⟨0, by omega⟩
    ⟨(fun k : Fin 4 => (5 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (6 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 4 => (5 : ℕ).testBit k.val), (fun k : Fin 4 => (0 : ℕ).testBit k.val), by decide⟩
    5
    (by rw [eq_2_0_0]; intro t ht; have := lower_3 t ht; omega)
    (by rw [eq_2_0_1]; intro t ht; have := lower_4 t ht; omega)

theorem lower_1 : ∀ t : ℕ, HasCircuitSize 6 f_1 t → 8 ≤ t := by
  exact size_ge_add_one_of_restrict f_1 ⟨0, by omega⟩ true
    ⟨(fun k : Fin 5 => (11 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (11 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    7 (by rw [eq_1_0_1]; exact lower_2)

theorem lower_5 : ∀ t : ℕ, HasCircuitSize 6 f_5 t → 8 ≤ t := by
  exact size_ge_add_one_of_restrict f_5 ⟨0, by omega⟩ true
    ⟨(fun k : Fin 5 => (18 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 5 => (11 : ℕ).testBit k.val), (fun k : Fin 5 => (0 : ℕ).testBit k.val), by decide⟩
    7 (by rw [eq_5_0_1]; exact lower_2)

theorem lower_0 : ∀ t : ℕ, HasCircuitSize 7 f_0 t → 10 ≤ t := by
  exact size_ge_add_two_of_restrict f_0 ⟨0, by omega⟩
    ⟨(fun k : Fin 6 => (22 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (23 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩
    ⟨(fun k : Fin 6 => (22 : ℕ).testBit k.val), (fun k : Fin 6 => (0 : ℕ).testBit k.val), by decide⟩
    8
    (by rw [eq_0_0_0]; intro t ht; have := lower_1 t ht; omega)
    (by rw [eq_0_0_1]; intro t ht; have := lower_5 t ht; omega)

end PEqualNP.Outside.V_meta_106004__k10.Helpers

theorem PEqualNP.Outside.V_meta_106004__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938369034491658928201400320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938369034491658928201400320 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) :=
  ⟨PEqualNP.Outside.V_meta_106004__k10.Helpers.upperHalf, PEqualNP.Outside.V_meta_106004__k10.Helpers.lower_0⟩
