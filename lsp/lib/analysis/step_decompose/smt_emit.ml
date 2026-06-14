open Util

let description (step : Smt_reconstruct.proof_step) =
  let rule =
    Smt_reconstruct.string_of_rule step.rule
  in

  match step.premises with
  | [] ->
      rule

  | premises ->
      Fmt.str
        "%s from %s"
        rule
        (String.concat ", " premises)


let render_proof_step
    (index : int)
    (step : Smt_reconstruct.proof_step) =
  let proof =
    if index = 1 then
      "SMT"
    else
      Fmt.str "<1>%d, SMT" (index - 1)
  in

  Fmt.str
    "<1>%d. %s\n\
     \  BY %s\n\
     \  \\* %s\n"
    index
    (Smt_expr.pretty step.conclusion)
    proof
    (description step)


let render_real_proof_steps
    (plan : Smt_reconstruct.proof_plan) =
  match plan.steps with
  | [] ->
      ""

  | steps ->
      let body =
        steps
        |> List.mapi
             (fun index step ->
               render_proof_step
                 (index + 1)
                 step)
        |> String.concat "\n"
      in

      let qed_index =
        List.length steps + 1
      in

      let qed =
        Fmt.str
          "<1>%d. QED\n\
           \  BY <1>%d\n"
          qed_index
          (qed_index - 1)
      in

      Fmt.str
        "%s\n%s"
        body
        qed


let code_action ~uri ~ps plan =
  let title =
    "⤮ Insert SMT-assisted decomposition"
  in

  let range =
    PS.full_range ps
  in

  let newText =
    render_real_proof_steps plan
  in

  ca_edit
    ~uri
    ~title
    ~range
    ~newText