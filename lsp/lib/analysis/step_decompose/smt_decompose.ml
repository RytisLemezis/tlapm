open Util

let core_id_set core =
  List.fold_left
    (fun acc id ->
      Smt_expr.StringSet.add id acc)
    Smt_expr.StringSet.empty
    core

let facts_from_core
    (core : string list)
    (facts : Smt_query.named_fact list) :
    Smt_query.named_fact list =
  let core_ids =
    core_id_set core
  in

  facts
  |> List.filter
       (fun (fact : Smt_query.named_fact) ->
         Smt_expr.StringSet.mem
           fact.id
           core_ids)

let reconstruct_with_core_fallback
    ~(goal : Smt_expr.t)
    ~(facts : Smt_query.named_fact list)
    ~(core : string list) :
    Smt_reconstruct.proof_plan option =
  let core_facts =
    facts_from_core core facts
  in

  match
    Smt_reconstruct.reconstruct
      goal
      core_facts
  with
  | Some plan ->
      Some plan

  | None ->
      Smt_reconstruct.reconstruct
        goal
        facts

let code_actions
    ~(uri : LspT.DocumentUri.t)
    ~(ps : PS.t)
    (sq : TL.Expr.T.sequent) :
    LspT.CodeAction.t list =
  match Smt_expr.obligation sq with
  | None ->
      []

  | Some (assumptions, goal) ->
      let query, facts =
        Smt_query.build
          assumptions
          goal
      in

      (match Smt_runner.run query with
      | Error _ ->
          []

      | Ok
          {
            Smt_runner.status =
              Smt_runner.Unsat;
            core;
            _;
          } -> (
          match
            reconstruct_with_core_fallback
              ~goal
              ~facts
              ~core
          with
          | None ->
              []

          | Some plan ->
              [
                Smt_emit.code_action
                  ~uri
                  ~ps
                  plan;
              ])

      | Ok
          {
            Smt_runner.status =
              Smt_runner.Sat;
            _;
          }
      | Ok
          {
            Smt_runner.status =
              Smt_runner.Unknown;
            _;
          } ->
          [])