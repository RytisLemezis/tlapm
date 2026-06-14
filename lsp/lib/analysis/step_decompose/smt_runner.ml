type status =
  | Sat
  | Unsat
  | Unknown

type result = {
  status : status;
  core : string list;
  stdout : string;
}

let protect f ~finally =
  match f () with
  | value ->
      finally ();
      value

  | exception exn ->
      finally ();
      raise exn

let read_all channel =
  let buffer =
    Buffer.create 4096
  in

  (try
     while true do
       Buffer.add_string buffer
         (input_line channel);

       Buffer.add_char buffer '\n'
     done
   with End_of_file ->
     ());

  Buffer.contents buffer

let with_temp_smt2 query f =
  let path =
    Filename.temp_file
      "tlaps-smt-decompose-"
      ".smt2"
  in

  let oc =
    open_out path
  in

  protect
    (fun () ->
      output_string oc query;
      close_out oc;
      f path)
    ~finally:(fun () ->
      close_out_noerr oc;

      try
        Sys.remove path
      with Sys_error _ ->
        ())

let is_core_name token =
  String.equal token "GOAL_NEGATED"
  ||
  (
    String.length token > 0
    &&
    Char.equal token.[0] 'H'
  )

let normalize_token token =
  let buffer =
    Buffer.create
      (String.length token)
  in

  String.iter
    (fun ch ->
      match ch with
      | '('
      | ')'
      | '\n'
      | '\r'
      | '\t' ->
          Buffer.add_char buffer ' '

      | _ ->
          Buffer.add_char buffer ch)
    token;

  Buffer.contents buffer

let core_of_stdout stdout =
  stdout
  |> normalize_token
  |> String.split_on_char ' '
  |> List.map String.trim
  |> List.filter (fun token ->
         String.length token > 0
         &&
         is_core_name token)

let status_of_stdout stdout =
  let lines =
    stdout
    |> String.split_on_char '\n'
    |> List.map String.trim
    |> List.filter (fun line ->
           String.length line > 0)
  in

  match lines with
  | "sat" :: _ ->
      Some Sat

  | "unsat" :: _ ->
      Some Unsat

  | "unknown" :: _ ->
      Some Unknown

  | _ ->
      None

let run query :
    (result, string) Stdlib.result =
  with_temp_smt2 query @@ fun path ->

  let cvc5 =
    Option.value
      ~default:"cvc5"
      (Sys.getenv_opt "CVC5_BIN")
  in

  let command =
    Fmt.str
      "%s --lang=smt2 %s"
      (Filename.quote cvc5)
      (Filename.quote path)
  in

  let stdout_ch =
    Unix.open_process_in command
  in

  let stdout =
    read_all stdout_ch
  in

  match Unix.close_process_in stdout_ch with
  | Unix.WEXITED 0 -> (
      match status_of_stdout stdout with
      | Some status ->
          let core =
            match status with
            | Unsat ->
                core_of_stdout stdout

            | Sat
            | Unknown ->
                []
          in

          Ok
            {
              status;
              core;
              stdout;
            }

      | None ->
          Error
            (Fmt.str
               "Could not parse cvc5 output: %s"
               stdout))

  | Unix.WEXITED code ->
      Error
        (Fmt.str
           "cvc5 exited with code %d"
           code)

  | Unix.WSIGNALED signal ->
      Error
        (Fmt.str
           "cvc5 terminated by signal %d"
           signal)

  | Unix.WSTOPPED signal ->
      Error
        (Fmt.str
           "cvc5 stopped by signal %d"
           signal)